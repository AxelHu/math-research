import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Two estimates on the same compact convex set. The second one
bounds the oscillation of the derivative on the segment to the new
point, retaining its length as a second small factor. -/
noncomputable section
namespace MovingExceptions.Motion
open Set Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {s : Set E} {f : E → F}

theorem uniform_change (hs : IsCompact s) (hv : Convex ℝ s) (h : AnalyticOnNhd ℝ f s) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x ∈ s, ‖f x‖ ≤ B) ∧
      ∀ x ∈ s, ∀ y ∈ s, ‖f y - f x‖ ≤ B*‖y-x‖ := by
  obtain ⟨C,hc⟩ := hs.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨D,hd⟩ := hs.exists_bound_of_continuousOn
    (f:=fderiv ℝ f) (fun x hx => (h x hx).fderiv.continuousAt.continuousWithinAt)
  let B := max 0 (max C D)
  have hc' : C ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hd' : D ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,le_max_left ..,fun x hx => (hc x hx).trans hc',?_⟩
  intro x hx y hy
  exact hv.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (h z hz).differentiableAt)
    (fun z hz => (hd z hz).trans hd') hx hy

theorem uniform_taylor (hs : IsCompact s) (hv : Convex ℝ s) (h : AnalyticOnNhd ℝ f s) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ L) ∧
      ∀ x ∈ s, ∀ y ∈ s, ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ L*‖y-x‖^2 := by
  obtain ⟨L,hl,hD,hL⟩ := uniform_change hs hv (f:=fderiv ℝ f) (fun t ht => (h t ht).fderiv)
  refine ⟨L,hl,hD,?_⟩
  intro x hx y hy
  let t := s ∩ closedBall x ‖y-x‖
  have ht : Convex ℝ t := hv.inter (convex_closedBall _ _)
  have hx' : x ∈ t := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hy' : y ∈ t := ⟨hy,mem_closedBall.mpr (dist_eq_norm _ _).le⟩
  rw [sq,← mul_assoc]
  apply ht.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (h z hz.1).differentiableAt) _ hx' hy'
  intro z hz
  exact (hL x hx z hz.1).trans (mul_le_mul_of_nonneg_left
    (by simpa [dist_eq_norm] using mem_closedBall.mp hz.2) hl)

end MovingExceptions.Motion
