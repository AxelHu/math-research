import CutOverlaps.PacketGainFreshSpan

/-! A single derivative scale for a whole band of nearby words. -/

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

theorem norm_common (D : Distortion.Data G.map Line.segment) (u v : Piece G)
    {C δ : ℝ} (large : 2*D.maximum ≤ C)
    (close : ∀ z, dist (u.act z) (v.act z) ≤ δ)
    (tiny : 4*δ ≤ v.width) {y : ℝ} (hy : y ∈ Line.segment) :
    Probe.comparable C ‖deriv u.wordFun y‖ v.width := by
  have bounds := abs_le.mp (u.width_close v close)
  have below : v.width ≤ 2*u.width := by linarith only [bounds.1,tiny]
  have above : u.width ≤ 2*v.width := by linarith only [bounds.2,tiny,v.width_pos]
  have nn : 0 ≤ D.maximum := zero_le_one.trans D.large
  obtain ⟨low,high⟩ := u.word_derivative D ⟨y,hy⟩
  constructor
  · refine high.trans ((u.width_upper D).trans ?_)
    exact (mul_le_mul_of_nonneg_left above nn).trans
      ((show D.maximum * (2*v.width) = 2*D.maximum*v.width by ring).le.trans
        (mul_le_mul_of_nonneg_right large v.width_pos.le))
  refine below.trans ?_
  have cmp : u.width ≤ D.maximum * ‖deriv u.wordFun y‖ := u.width_le.trans low
  have h := mul_le_mul_of_nonneg_left cmp (by norm_num : (0:ℝ)≤2)
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right large (norm_nonneg _))

end Piece
end DistinctPressure.PacketGain
