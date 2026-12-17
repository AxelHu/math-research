import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
open Filter Set Function Metric
open scoped Topology

/-!
Continuation through a pin. The squared analytic gauge is not assumed
analytic at zero. Its derivative, composed with an analytic *curve*,
has removable singularities because of exact real homogeneity.
-/

namespace ProductFibres

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A one-homogeneous map, analytic away from zero, is analytic along
every analytic arc, including through isolated zeros of arbitrary order. -/
theorem analytic_arc_of_homogeneous {J : E → F}
    (ha : ∀ x : E, x ≠ 0 → AnalyticAt ℝ J x)
    (hj : ∀ (a : ℝ) (x : E), J (a • x) = a • J x)
    {g : ℝ → E} {t : ℝ} (hg : AnalyticAt ℝ g t) : AnalyticAt ℝ (J ∘ g) t := by
  by_cases h : ∀ᶠ u in 𝓝 t, g u = 0
  · apply (analyticAt_const (v := J 0)).congr
    filter_upwards [h] with u hu using congrArg J hu.symm
  obtain ⟨n, v, hv, hn, hh⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have hl : AnalyticAt ℝ (fun u : ℝ => u - t) t := analyticAt_id.sub analyticAt_const
  apply ((hl.pow n).smul ((ha _ hn).comp hv)).congr
  filter_upwards [hh] with u hu
  change (u - t) ^ n • J (v u) = J (g u)
  rw [hu, hj]

/-- The derivative of a differentiable degree-two function is homogeneous
for all real scalars, not just for positive ones. -/
theorem degree_two_derivative {Q : E → ℝ} {J : E → E →L[ℝ] ℝ}
    (hQ : ∀ (a : ℝ) (x : E), Q (a • x) = a ^ 2 * Q x)
    (hJ : ∀ x : E, HasFDerivAt Q (J x) x)
    (a : ℝ) (x : E) : J (a • x) = a • J x := by
  have hn : ∀ (b : ℝ), b ≠ 0 → ∀ y : E, J (b • y) = b • J y := by
    intro b hb y
    have hl := (hJ (b • y)).comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul b)
    have hr := (hJ y).const_smul (b ^ 2)
    have hd := hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall (hQ b)))
    ext z
    have h := congrArg (fun L : E →L[ℝ] ℝ => L z) hd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at h ⊢
    rw [pow_two, mul_assoc] at h
    exact mul_left_cancel₀ hb h
  by_cases h : a = 0
  · subst a
    ext z
    have he := congrArg (fun L : E →L[ℝ] ℝ => L z) (hn (-1) (by norm_num) 0)
    simp only [smul_zero, ContinuousLinearMap.smul_apply, smul_eq_mul] at he
    simp only [zero_smul, ContinuousLinearMap.zero_apply]
    linarith
  exact hn a h x

/-- Local vanishing propagates over any connected open set without
requiring joint analyticity. Only restrictions to lines are used. -/
theorem line_identity {U : Set E} (hu : IsOpen U) (hc : IsPreconnected U)
    {f : E → F} (ha : ∀ (x y : E) (t : ℝ), AffineMap.lineMap x y t ∈ U →
      AnalyticAt ℝ (f ∘ AffineMap.lineMap x y) t)
    {x₀ : E} (hx₀ : x₀ ∈ U) (hf : ∀ᶠ u in 𝓝 x₀, f u = 0) :
    ∀ x ∈ U, f x = 0 := by
  let S := {x : E | ∀ᶠ y in 𝓝 x, f y = 0}
  have op : IsOpen S := isOpen_setOf_eventually_nhds
  have cov : U ⊆ S ∪ (closure S)ᶜ := by
    intro z hz
    by_cases h : z ∈ closure S
    · left
      obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.mp hu z hz
      obtain ⟨x, hx, hS⟩ := mem_closure_iff_nhds.mp h _ (ball_mem_nhds z hr)
      change ∀ᶠ y in 𝓝 z, f y = 0
      filter_upwards [ball_mem_nhds z hr] with y hy
      let l : ℝ → E := AffineMap.lineMap x y
      have hA : AnalyticOnNhd ℝ (f ∘ l) (Icc (0 : ℝ) 1) :=
        fun t ht => ha x y t (hU ((convex_ball z r).mapsTo_lineMap hx hy ht))
      have hl : Tendsto l (𝓝 0) (𝓝 x) := by
        have hlc : Continuous l := by
          unfold l
          fun_prop
        simpa [l] using hlc.tendsto (0 : ℝ)
      have heq : (f ∘ l) =ᶠ[𝓝 0] (fun _ => 0) := hl.eventually hS
      have he := hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) heq (right_mem_Icc.mpr zero_le_one)
      simpa [l] using he
    · exact Or.inr h
  have hsub := hc.subset_left_of_subset_union op isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) cov ⟨x₀, hx₀, hf⟩
  exact fun x hx => (show ∀ᶠ y in 𝓝 x, f y = 0 from hsub hx).self_of_nhds

section
variable [CompleteSpace F] {U : Set E} {g : E → F}

/-- The derivative identity along the leaf direction w continues even
when the preimage of the pin separates the domain. -/
theorem leaf_continue (hu : IsOpen U) (hc : IsPreconnected U)
    {J : F → F →L[ℝ] ℝ} (ha : ∀ x : F, x ≠ 0 → AnalyticAt ℝ J x)
    (hj : ∀ (a : ℝ) (x : F), J (a • x) = a • J x)
    (hg : AnalyticOnNhd ℝ g U) (p : F) (w : E)
    {x₀ : E} (hx₀ : x₀ ∈ U)
    (hf : ∀ᶠ u in 𝓝 x₀, J (g u - p) (fderiv ℝ g u w) = 0) :
    ∀ x ∈ U, J (g x - p) (fderiv ℝ g x w) = 0 := by
  refine line_identity (f := fun u => J (g u - p) (fderiv ℝ g u w)) hu hc ?_ hx₀ hf
  intro x y t h
  have hl : AnalyticAt ℝ (⇑(AffineMap.lineMap (k := ℝ) x y)) t := by
    change AnalyticAt ℝ (fun r : ℝ => r • (y - x) + x) t
    exact (analyticAt_id.smul analyticAt_const).add analyticAt_const
  have a : AnalyticAt ℝ (fun r : ℝ => g (AffineMap.lineMap x y r) - p) t :=
    ((hg _ h).comp hl).sub analyticAt_const
  have b := (((ContinuousLinearMap.apply ℝ F) w).analyticAt _).comp ((hg _ h).fderiv.comp hl)
  exact ((ContinuousLinearMap.apply (E := F) ℝ ℝ).analyticAt_bilinear _).comp₂ b
    (analytic_arc_of_homogeneous ha hj a)


/-- At any preimage of the pin the leaf direction is actually in the
kernel of the differential of g. The input gauge may be any analytic
degree-two function off zero with no additional real zeros. -/
theorem pin_kills_leaf (hu : IsOpen U) (hc : IsPreconnected U)
    {Q : F → ℝ} {J : F → F →L[ℝ] ℝ}
    (hQ : ∀ (a : ℝ) (v : F), Q (a • v) = a ^ 2 * Q v)
    (hz : ∀ v : F, Q v = 0 ↔ v = 0)
    (ha : ∀ v : F, v ≠ 0 → AnalyticAt ℝ J v)
    (hJ : ∀ v : F, HasFDerivAt Q (J v) v)
    (hg : AnalyticOnNhd ℝ g U) (p : F) (w : E)
    {x₀ : E} (hx₀ : x₀ ∈ U)
    (hf : ∀ᶠ u in 𝓝 x₀, J (g u - p) (fderiv ℝ g u w) = 0)
    {x : E} (hx : x ∈ U) (hp : g x = p) :
    fderiv ℝ g x w = 0 := by
  have he := leaf_continue hu hc ha (degree_two_derivative hQ hJ) hg p w hx₀ hf
  let l : ℝ → E := fun t => x + t • w
  have hl : ∀ t, HasDerivAt l w t := by
    intro t
    simpa [l] using (((hasDerivAt_id t).smul_const w).const_add x)
  have h₀ : l 0 = x := by simp [l]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp
    ((hl 0).continuousAt (hu.mem_nhds (h₀.symm ▸ hx)))
  let f : ℝ → F := fun t => g (l t) - p
  have hd : ∀ t ∈ ball (0 : ℝ) r, HasDerivAt f (fderiv ℝ g (l t) w) t :=
    fun t ht => (((hg _ (hrU ht)).differentiableAt.hasFDerivAt.sub_const p).comp_hasDerivAt t
      (hl t))
  have hdQ : ∀ t ∈ ball (0 : ℝ) r, HasDerivAt (Q ∘ f) 0 t := by
    intro t ht
    have h := (hJ (f t)).comp_hasDerivAt t (hd t ht)
    rwa [show J (f t) (fderiv ℝ g (l t) w) = 0 from he _ (hrU ht)] at h
  have hf₀ : f 0 = 0 := by simp [f, h₀, hp]
  have hconst : f =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t ht
    have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) r).isPreconnected
      (fun u h => (hdQ u h).differentiableAt.differentiableWithinAt)
      (fun u h => (hdQ u h).deriv) ht (mem_ball_self hr)
    exact (hz _).mp (hh.trans ((hz _).mpr hf₀))
  have hz' := (hd 0 (mem_ball_self hr)).unique ((hasDerivAt_const 0 (0 : F)).congr_of_eventuallyEq hconst)
  rwa [h₀] at hz'

end
end ProductFibres
