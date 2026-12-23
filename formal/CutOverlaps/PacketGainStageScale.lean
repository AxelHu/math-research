import CutOverlaps.PacketGainStageClass

/-! Concatenating two stopped pieces costs one distortion constant,
independently of the length of either spelling. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Piece

def cost (u : Piece G) := Pressure.loss G.family.system.scale u.value.val

theorem cost_lower (u v : Piece G) : u.cost + v.cost ≤ (u.join v).cost := by
  have le := bits_le (G.family.system.scale_pos (u.join v).value.property)
    (G.family.system.submult u.value.val v.value.val)
  rw [bits_mul (G.family.system.scale_pos u.value.property)
    (G.family.system.scale_pos v.value.property)] at le
  unfold cost Pressure.loss
  rw [← neg_add]
  exact neg_le_neg le

theorem cost_upper (D : Distortion.Data G.map Line.segment) (u v : Piece G) :
    (u.join v).cost ≤ u.cost + v.cost + Pressure.bits D.maximum := by
  let a := u.cost + Pressure.bits D.maximum
  have hu := word_scale D u.value.property
  have low (x y : unitInterval) : (2:ℝ)^(-a) * dist x y ≤ dist (u.act x) (u.act y) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),inv_mul_le_iff₀ (by positivity)]
    exact hu x y
  have le := LipEnd.scale_mul_ge (f := u.value.val)
    (show (0:ℝ) < 2^(-a) by positivity) low v.value.val
  have pv := G.family.system.scale_pos v.value.property
  have cmp := bits_le (mul_pos (by positivity) pv) le
  rw [bits_mul (by positivity) pv,bits_two_rpow] at cmp
  change - Pressure.bits (LipEnd.scale (u.value.val * v.value.val)) ≤
    u.cost + - Pressure.bits (LipEnd.scale v.value.val) + Pressure.bits D.maximum
  change - (u.cost + Pressure.bits D.maximum) + Pressure.bits (LipEnd.scale v.value.val) ≤
    Pressure.bits (LipEnd.scale (u.value.val * v.value.val)) at cmp
  linarith only [cmp]

end Piece
end DistinctPressure.PacketGain
