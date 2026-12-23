import CutOverlaps.PacketGainFreshWord

/-! Endpoint gaps give a common normalization for close candidates.
Only one bounded distortion is paid at this step. -/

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

def width (u : Piece G) := dist (u.act 0) (u.act 1)

theorem width_pos (u : Piece G) : 0 < u.width :=
  dist_pos.mpr (fun eq => zero_ne_one (u.cancel eq))

theorem width_le (u : Piece G) : u.width ≤ LipEnd.scale u.value.val := by
  rw [← CutOverlaps.History.Tail.tol_cost]
  exact CutOverlaps.History.Tail.span u 0 1

theorem width_lower (u : Piece G) :
    tolerance (u.length * symbolCost G) ≤ u.width := by
  have le := raw_charge u.value.property 0 1
  rw [show dist (0:unitInterval) 1 = 1 by simp [Subtype.dist_eq,Real.dist_eq]] at le
  rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_le_iff_one_le_mul₀
    (by positivity)]
  rw [mul_comm]
  exact le

theorem width_upper (D : Distortion.Data G.map Line.segment) (u : Piece G) :
    LipEnd.scale u.value.val ≤ D.maximum * u.width := by
  obtain ⟨z,eq⟩ := u.extends_word.secant 0 1
  rw [show dist (0:unitInterval) 1 = 1 by simp [Subtype.dist_eq,Real.dist_eq],
    mul_one,← Real.norm_eq_abs] at eq
  rw [width,eq]
  exact (u.word_derivative D z).1

theorem width_close (u v : Piece G) {δ : ℝ}
    (close : ∀ z, dist (u.act z) (v.act z) ≤ δ) :
    |u.width - v.width| ≤ 2*δ := by
  have a := dist_triangle4 (u.act 0) (v.act 0) (v.act 1) (u.act 1)
  have b := dist_triangle4 (v.act 0) (u.act 0) (u.act 1) (v.act 1)
  rw [dist_comm (v.act 1) (u.act 1)] at a
  rw [dist_comm (v.act 0) (u.act 0)] at b
  unfold width
  exact abs_le.mpr ⟨by linarith only [close 0,close 1,b],by linarith only [close 0,close 1,a]⟩

end Piece
end DistinctPressure.PacketGain
