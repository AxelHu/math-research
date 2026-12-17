import ProductFibres.ThroughZero

/-!
The scalar trace of a pinned distance row cannot be constant on ANY
open patch, provided it is evaluated on a nonzero tangent vector.
No joint analytic continuation through the zero of the gauge is used.
-/

namespace ConditionalPowers
open Filter Set Function Metric
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem euler_two {Q : F → ℝ} {J : F → F →L[ℝ] ℝ}
    (hQ : ∀ (a : ℝ) (v : F), Q (a • v) = a ^ 2 * Q v)
    (hJ : ∀ v : F, HasFDerivAt Q (J v) v) (v : F) :
    J v v = 2 * Q v := by
  have hd : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have h₁ := (hJ ((1 : ℝ) • v)).comp_hasDerivAt 1 hd
  have h₂ := ((hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_id (1 : ℝ))).mul_const (Q v)
  have h := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards with a
    simp [hQ, pow_two]))
  norm_num at h
  exact h

/-- If the derivative of the analytic input along w is nonzero then
the translated gauge differential evaluated on this fixed vector
cannot have a locally constant value. -/
theorem patch_nonconstant {U : Set E} (hu : IsOpen U) (hc : IsPreconnected U)
    {Q : F → ℝ} {J : F → F →L[ℝ] ℝ}
    (hQ : ∀ (a : ℝ) (v : F), Q (a • v) = a ^ 2 * Q v)
    (hz : ∀ v : F, Q v = 0 ↔ v = 0)
    (ha : ∀ v : F, v ≠ 0 → AnalyticAt ℝ J v)
    (hJ : ∀ v : F, HasFDerivAt Q (J v) v)
    {g : E → F} (hg : AnalyticOnNhd ℝ g U)
    {x z : E} (hx : x ∈ U) (hz' : z ∈ U)
    (w : E) (h : fderiv ℝ g x w ≠ 0) (b : ℝ) :
    ¬ (∀ᶠ u in 𝓝 z, J (g u - g x) (fderiv ℝ g x w) = b) := by
  intro hloc
  let v := fderiv ℝ g x w
  have hj := ProductFibres.degree_two_derivative hQ hJ
  let D : E → ℝ := fun u => J (g u - g x) v - b
  have hglob : ∀ u ∈ U, D u = 0 := by
    refine ProductFibres.line_identity hu hc ?_ hz' ?_
    · intro a c t hm
      have hl : AnalyticAt ℝ (⇑(AffineMap.lineMap (k := ℝ) a c)) t := by
        change AnalyticAt ℝ (fun r : ℝ => r • (c - a) + a) t
        exact (analyticAt_id.smul analyticAt_const).add analyticAt_const
      have h1 : AnalyticAt ℝ (fun r : ℝ => g (AffineMap.lineMap a c r) - g x) t :=
        ((hg _ hm).comp hl).sub analyticAt_const
      have h2 := ProductFibres.analytic_arc_of_homogeneous ha hj h1
      exact ((((ContinuousLinearMap.apply ℝ ℝ) v).analyticAt _).comp h2).sub analyticAt_const
    · filter_upwards [hloc] with u h' using sub_eq_zero.mpr h'
  have hzero := hj 0 (0 : F)
  simp only [zero_smul] at hzero
  have hb : b = 0 := by simpa [D, hzero] using hglob x hx
  let l : ℝ → E := fun t => x + t • w
  have h₀ : l 0 = x := by simp [l]
  have hd : HasDerivAt l w 0 := by
    simpa [l] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
  have ht := ((hg _ (show l 0 ∈ U by rwa [h₀])).differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hd
  have hder : HasDerivAt (g ∘ l) v 0 := by simpa only [h₀, v] using ht
  have hc' : ContinuousAt (fun y => J y v) v :=
    (ha v h).continuousAt.clm_apply continuousAt_const
  have ht' := hc'.tendsto.comp (hasDerivAt_iff_tendsto_slope_zero.mp hder)
  have hu' : ∀ᶠ r in 𝓝[≠] (0 : ℝ), l r ∈ U :=
    (tendsto_nhdsWithin_of_tendsto_nhds hd.continuousAt).eventually
      (hu.eventually_mem (by rwa [h₀]))
  have hv : J v v = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq ht' tendsto_const_nhds ?_
    filter_upwards [hu'] with r hr
    have hr' := hglob _ hr
    simp only [D, hb, sub_zero] at hr'
    simp only [Function.comp_apply, zero_add, h₀, hj, ContinuousLinearMap.smul_apply,
      hr', smul_zero]
  rw [euler_two hQ hJ] at hv
  exact h ((hz _).mp (by linarith))

end ConditionalPowers
