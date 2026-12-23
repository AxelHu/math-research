import CutOverlaps.PacketGainFreshSuffix

/-! An actual analytic representative of each original piece.
The choice of the spelling is immaterial on the closed interval. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Probe
namespace Piece

def wordFun (u : Piece G) : ℝ → ℝ :=
  composeMaps G.map u.length (spelling (G := G) u.value.property).choose

theorem extends_word (u : Piece G) : Extends u.act u.wordFun :=
  (spelling (G := G) u.value.property).choose_spec

theorem word_eq (u : Piece G) (z : unitInterval) :
    u.wordFun z = (u.act z:ℝ) := (u.extends_word.agrees z).symm

theorem spells (u : Piece G) : Probe.Spells G.map u.wordFun := by
  let w := (spelling (G := G) u.value.property).choose
  exact ⟨u.length,block 0 u.length w,maps_agree _ _ (read_extend _)⟩

theorem word_join (u v : Piece G) (z : unitInterval) :
    (u.join v).wordFun z = u.wordFun (v.wordFun z) := by
  rw [u.join v |>.word_eq,v.word_eq,u.word_eq,join_act]

theorem word_derivative (u : Piece G) (D : Distortion.Data G.map Line.segment)
    (x : unitInterval) :
    LipEnd.scale u.value.val ≤ D.maximum * ‖deriv u.wordFun x‖ ∧
      ‖deriv u.wordFun x‖ ≤ LipEnd.scale u.value.val := by
  refine ⟨?_,by rw [Real.norm_eq_abs]; exact u.extends_word.deriv_le x⟩
  have d := (word_scale D u.value.property).derivative u.extends_word x
  rw [Pressure.loss,Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_neg (by norm_num : (0:ℝ)≤2),pow_bits (G.family.system.scale_pos u.value.property),
    pow_bits (zero_lt_one.trans_le D.large),mul_assoc,le_inv_mul_iff₀
      (G.family.system.scale_pos u.value.property),mul_one] at d
  simpa only [Real.norm_eq_abs] using d

end Piece
end DistinctPressure.PacketGain
