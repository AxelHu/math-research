import CutOverlaps.PairRadial

/-! Global bounds on the interval obtained by choosing just one
mean-value point for each secant, without splitting orientations. -/

noncomputable section
open Set
namespace CutOverlaps.Line.Swap

variable {u : ℝ → ℝ} {x y : ℝ}

theorem secant (smooth : AnalyticOnNhd ℝ u segment)
    (hx : x ∈ segment) (hy : y ∈ segment) :
    ∃ z ∈ segment, dist (u x) (u y) = |deriv u z| * dist x y := by
  have ordered {s t : ℝ} (hs : s ∈ segment) (ht : t ∈ segment) (lt : s < t) :
      ∃ z ∈ segment, dist (u t) (u s) = |deriv u z| * dist t s := by
    have sub : Icc s t ⊆ segment := (convex_Icc _ _).ordConnected.out hs ht
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope u lt
      (fun _ h => (smooth _ (sub h)).continuousAt.continuousWithinAt)
      (fun _ h => (smooth _ (sub (Ioo_subset_Icc_self h))).differentiableAt.differentiableWithinAt)
    refine ⟨z,sub (Ioo_subset_Icc_self hz),?_⟩
    rw [Real.dist_eq,Real.dist_eq,←abs_mul,e,div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')]
  rcases lt_trichotomy y x with lt|eq|gt
  · exact ordered hy hx lt
  · exact ⟨x,hx,by simp [eq]⟩
  obtain ⟨z,hz,e⟩ := ordered hx hy gt
  exact ⟨z,hz,by rw [dist_comm,dist_comm x,e]⟩

theorem bounded (smooth : AnalyticOnNhd ℝ u segment) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ segment, ∀ y ∈ segment, dist (u x) (u y) ≤ C * dist x y := by
  obtain ⟨z,hz,hi⟩ := isCompact_Icc.exists_isMaxOn ⟨0,origin⟩ smooth.deriv.continuousOn.abs
  refine ⟨|deriv u z| + 1,add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one,?_⟩
  intro x hx y hy
  obtain ⟨w,hw,e⟩ := secant smooth hx hy
  rw [e]
  exact mul_le_mul_of_nonneg_right
    ((hi hw).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg

theorem Regular.bounds (r : Regular u) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ x ∈ segment, ∀ y ∈ segment,
      lo * dist x y ≤ dist (u x) (u y) ∧ dist (u x) (u y) ≤ hi * dist x y := by
  obtain ⟨z,hz,low⟩ := isCompact_Icc.exists_isMinOn ⟨0,origin⟩ r.smooth.deriv.continuousOn.abs
  obtain ⟨M,hM,high⟩ := bounded r.smooth
  refine ⟨|deriv u z|,M,abs_pos.mpr (r.nz z hz),hM,?_⟩
  intro x hx y hy
  obtain ⟨w,hw,e⟩ := secant r.smooth hx hy
  exact ⟨e.symm ▸ mul_le_mul_of_nonneg_right (low hw) dist_nonneg,high x hx y hy⟩

theorem constant_of_zero (smooth : AnalyticOnNhd ℝ u segment)
    (zero : ∀ x ∈ segment, deriv u x = 0) (hx : x ∈ segment) (hy : y ∈ segment) :
    u x = u y := by
  obtain ⟨w,hw,e⟩ := secant smooth hx hy
  rw [zero w hw,abs_zero,zero_mul] at e
  exact dist_eq_zero.mp e

end CutOverlaps.Line.Swap
