import ConditionalPowers.Translation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Applying a band kernel to a cylinder law is stable under the
Taylor approximation of its observation map. -/
namespace ConditionalPowers.TaylorSmoothing

open MeasureTheory Set
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

noncomputable def smoothed (μ : Measure X) (ψ : E → ℝ) (F : X → E) (z : E) : ℝ :=
  ∫ x, ψ (z-F x) ∂μ

/-- The L¹ error from changing a map under a smoothing kernel is at
most the average translation error of that kernel. A uniform
first-order error bound is not needed here. -/
theorem integrated_smoothed_perturbation (μ : Measure X) [IsFiniteMeasure μ]
    (base : Measure E) [SFinite base] [base.IsAddRightInvariant]
    (ψ : E → ℝ) (hψ : Measurable ψ) (F G : X → E)
    (hF : Measurable F) (hG : Measurable G)
    (hIntF : ∀ z, Integrable (fun x => ψ (z-F x)) μ)
    (hIntG : ∀ z, Integrable (fun x => ψ (z-G x)) μ) :
    (∫⁻ z, ‖smoothed μ ψ F z-smoothed μ ψ G z‖ₑ ∂base) ≤
    ∫⁻ x, (∫⁻ z, ‖ψ (z+(G x-F x))-ψ z‖ₑ ∂base) ∂μ := by
  let A (z : E) (x : X) := ‖ψ (z-F x)-ψ (z-G x)‖ₑ
  have hA : Measurable (fun p : E × X => A p.1 p.2) :=
    ((hψ.comp (measurable_fst.sub (hF.comp measurable_snd))).sub
      (hψ.comp (measurable_fst.sub (hG.comp measurable_snd)))).enorm
  calc
    _ ≤ ∫⁻ z, ∫⁻ x, A z x ∂μ ∂base := by
      apply lintegral_mono
      intro z
      change ‖(∫ x, ψ (z-F x) ∂μ) - (∫ x, ψ (z-G x) ∂μ)‖ₑ ≤ _
      rw [←integral_sub (hIntF z) (hIntG z)]
      exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, ∫⁻ z, A z x ∂base ∂μ := lintegral_lintegral_swap hA.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      let B (z : E) := ‖ψ (z+(G x-F x))-ψ z‖ₑ
      have e : (fun z => A z x) = fun z => B (z + -G x) := by
        funext z
        dsimp [A,B]
        congr 2 <;> abel
      rw [e,lintegral_add_right_eq_self]

/-- A kernel with L¹ translation constant L pays only L times the
average discrepancy between the maps. Specializing the discrepancy
to the quadratic Taylor error gives the manuscript's smoothing loss. -/
theorem smoothed_perturbation_le (μ : Measure X) [IsFiniteMeasure μ]
    (base : Measure E) [SFinite base] [base.IsAddRightInvariant]
    (ψ : E → ℝ) (hψ : Measurable ψ) (F G : X → E)
    (hF : Measurable F) (hG : Measurable G)
    (hIntF : ∀ z, Integrable (fun x => ψ (z-F x)) μ)
    (hIntG : ∀ z, Integrable (fun x => ψ (z-G x)) μ) (L τ : ℝ≥0∞)
    (hτ : ∀ x, ‖G x-F x‖ₑ ≤ τ)
    (hShift : ∀ h : E, (∫⁻ z, ‖ψ (z+h)-ψ z‖ₑ ∂base) ≤ L*‖h‖ₑ) :
    (∫⁻ z, ‖smoothed μ ψ F z-smoothed μ ψ G z‖ₑ ∂base) ≤ L*τ*μ univ := by
  refine (integrated_smoothed_perturbation μ base ψ hψ F G hF hG hIntF hIntG).trans ?_
  calc
    _ ≤ ∫⁻ _ : X, L*τ ∂μ :=
      lintegral_mono fun x => (hShift _).trans (mul_le_mul_right (hτ x) _)
    _ = _ := lintegral_const _


omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- On a source ball, a Lipschitz bound on the derivative supplies
the quadratic Taylor approximation required in the band argument.
The bound is uniform over the actual points of the stopped cylinder. -/
theorem quadratic_linearization {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedSpace ℝ E] (F : U → E) (dF : U → U →L[ℝ] E)
    (x₀ : U) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hDeriv : ∀ x ∈ Metric.ball x₀ R, HasFDerivAt F (dF x) x)
    (hLip : ∀ x ∈ Metric.ball x₀ R, ‖dF x-dF x₀‖ ≤ C*‖x-x₀‖)
    (x : U) (hx : x ∈ Metric.ball x₀ R) :
    ‖F x-(F x₀+dF x₀ (x-x₀))‖ ≤ C*R^2 := by
  let L : U → E := fun z => F x₀+dF x₀ (z-x₀)
  let H : U → E := fun z => F z-L z
  have lHas (z : U) : HasFDerivAt L (dF x₀) z := by
    have hA := (dF x₀).hasFDerivAt.comp z (hasFDerivAt_sub_const (𝕜:=ℝ) x₀)
    simpa only [L,Function.comp_apply,ContinuousLinearMap.comp_id] using hA.const_add (F x₀)
  have hD (z : U) (hz : z ∈ Metric.ball x₀ R) :
      HasFDerivWithinAt H (dF z-dF x₀) (Metric.ball x₀ R) z :=
    ((hDeriv z hz).sub (lHas z)).hasFDerivWithinAt
  have hBound (z : U) (hz : z ∈ Metric.ball x₀ R) : ‖dF z-dF x₀‖ ≤ C*R := by
    apply (hLip z hz).trans
    exact mul_le_mul_of_nonneg_left (show ‖z-x₀‖ ≤ R from (show ‖z-x₀‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using hz).le) hC
  have hDiff := (convex_ball x₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le hD hBound
    (Metric.mem_ball_self hR) hx
  have h0 : H x₀ = 0 := by simp [H,L]
  have hLen : ‖x-x₀‖ ≤ R := (show ‖x-x₀‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using hx).le
  rw [h0,sub_zero] at hDiff
  exact hDiff.trans ((mul_le_mul_of_nonneg_left hLen (mul_nonneg hC hR.le)).trans_eq (by ring))


/-- Combined cylinder Taylor smoothing estimate. Substituting the
kernel translation constant proportional to frequency A and cylinder
radius exp(-s) gives the A exp(-2s) loss in the manuscript. -/
theorem cylinder_taylor_smoothing {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ]
    (base : Measure E) [SFinite base] [base.IsAddRightInvariant] (ψ : E → ℝ) (hψ : Measurable ψ)
    (F : U → E) (dF : U → U →L[ℝ] E) (x₀ : U) (code : X → U) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hRange : ∀ z, code z ∈ Metric.ball x₀ R)
    (hDeriv : ∀ x ∈ Metric.ball x₀ R, HasFDerivAt F (dF x) x)
    (hLip : ∀ x ∈ Metric.ball x₀ R, ‖dF x-dF x₀‖ ≤ C*‖x-x₀‖)
    (hActual : Measurable (F ∘ code))
    (hAffine : Measurable (fun z => F x₀+dF x₀ (code z-x₀)))
    (hIntF : ∀ z, Integrable (fun x => ψ (z-F (code x))) μ)
    (hIntG : ∀ z, Integrable (fun x => ψ (z-(F x₀+dF x₀ (code x-x₀)))) μ)
    (L : ℝ≥0∞)
    (hShift : ∀ h : E, (∫⁻ z, ‖ψ (z+h)-ψ z‖ₑ ∂base) ≤ L*‖h‖ₑ) :
    (∫⁻ z, ‖smoothed μ ψ (F ∘ code) z-
      smoothed μ ψ (fun x => F x₀+dF x₀ (code x-x₀)) z‖ₑ ∂base) ≤
        L*ENNReal.ofReal (C*R^2)*μ univ := by
  apply smoothed_perturbation_le μ base ψ hψ _ _ hActual hAffine hIntF hIntG L _
    (fun x => ?_) hShift
  rw [←ofReal_norm_eq_enorm,norm_sub_rev]
  exact ENNReal.ofReal_le_ofReal (quadratic_linearization F dF x₀ hR hC hDeriv hLip (code x) (hRange x))

end ConditionalPowers.TaylorSmoothing
