import ConditionalPowers.GaussianPairs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A weighted square bound for reproducing kernels. No regularity of
the target measure is used at the pointwise stage. -/
noncomputable section
namespace ConditionalPowers.WeightedSampling

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace
variable {Y : Type*} [MeasurableSpace Y]

/-- Cauchy--Schwarz with a finite unnormalized law. -/
theorem square_integral_le (μ : Measure Y) [IsFiniteMeasure μ] (U : Y → ℝ)
    (hU : Integrable U μ) (hUU : Integrable (fun y => (U y)^2) μ) :
    (∫ y, U y ∂μ)^2 ≤ μ.real univ * ∫ y, (U y)^2 ∂μ := by
  let M := μ.real univ
  by_cases hm : M=0
  · have hμ0 : μ univ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ univ)).mp hm
    have hμ : μ=0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [hμ]
  have hm' : 0<M := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm)
  let I := ∫ y, U y ∂μ
  let J := ∫ y, (U y)^2 ∂μ
  let a := I/M
  have hpol : 0 ≤ ∫ y, (U y)^2-2*a*U y+a^2 ∂μ :=
    integral_nonneg fun y => by
      change 0 ≤ U y ^ 2 - 2*a*U y + a^2
      nlinarith only [sq_nonneg (U y-a)]
  have e : 0 ≤ J-2*a*I+M*a^2 := by
    have h := integral_add (hUU.sub (hU.const_mul (2*a))) (integrable_const (a^2) (μ := μ))
    change (∫ y, (U y)^2 - 2*a*U y+a^2 ∂μ) =
      (∫ y, (U y)^2 - 2*a*U y ∂μ) + (∫ _ : Y, a^2 ∂μ) at h
    rw [h] at hpol
    have h' := integral_sub hUU (hU.const_mul (2*a))
    change (∫ y, (U y)^2 - 2*a*U y ∂μ) = (∫ y, (U y)^2 ∂μ) -
      (∫ y, 2*a*U y ∂μ) at h'
    rw [h',integral_const_mul (2*a) U,integral_const,smul_eq_mul] at hpol
    exact hpol
  have ea : M*a=I := by dsimp [a]; field_simp
  have h := mul_nonneg hm'.le e
  change I^2 ≤ M*J
  nlinarith only [h,
    congrArg (fun x : ℝ => x * I) ea,
    congrArg (fun x : ℝ => x^2) ea]


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Exact weighted Cauchy--Schwarz applied to an actual reproducing
convolution, with the constant independent of the evaluation point. -/
theorem reproduce_square (g : SchwartzMap V ℂ) (F : V → ℂ)
    (hF : Continuous F) {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C) (x : V)
    (hRep : F x = ∫ y, g (x-y)*F y) :
    ‖F x‖^2 ≤ (∫ y : V, ‖g y‖) * ∫ y : V, ‖g (x-y)‖*‖F y‖^2 := by
  let W (y : V) : ℝ≥0 := ‖g (x-y)‖₊
  let κ : Measure V := volume.withDensity fun y => (W y : ℝ≥0∞)
  have hmp := (volume : Measure V).measurePreserving_sub_left x
  have hem := (MeasurableEquiv.subLeft x).measurableEmbedding
  have hg := (hmp.integrable_comp_emb hem).mpr (g.integrable (μ := (volume : Measure V)))
  have hW : Measurable W :=
    (g.continuous.comp (continuous_const.sub continuous_id)).nnnorm.measurable
  letI : IsFiniteMeasure κ := by
    have H := isFiniteMeasure_withDensity_ofReal hg.norm.hasFiniteIntegral
    simpa only [Function.comp_apply,ofReal_norm_eq_enorm] using H
  have hU : Integrable (fun y => ‖F y‖) κ := by
    refine (integrable_const C).mono' hF.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hC y
  have hUU : Integrable (fun y => ‖F y‖^2) κ := by
    refine (integrable_const (C^2)).mono' (hF.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC y) 2
  have changeMeasure (H : V → ℝ) :
      (∫ y, H y ∂κ) = ∫ y, ‖g (x-y)‖*H y := by
    change (∫ y, H y ∂volume.withDensity (fun y => (W y : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hW]
    rfl
  have hm : κ.real univ = ∫ y : V, ‖g y‖ := by
    have h := changeMeasure (fun _ => (1:ℝ))
    rw [integral_const,smul_eq_mul,mul_one] at h
    simp only [mul_one] at h
    exact h.trans (hmp.integral_comp hem (fun y : V => ‖g y‖))
  have hNorm : ‖F x‖ ≤ ∫ y, ‖F y‖ ∂κ := by
    rw [hRep,changeMeasure]
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun y : V => g (x-y)*F y)
  have H := square_integral_le κ (fun y => ‖F y‖) hU hUU
  rw [hm,changeMeasure (fun y => ‖F y‖^2)] at H
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans H

/-- The square bound in nonnegative form, ready for Tonelli with an
arbitrary Frostman target measure. -/
theorem reproduce_square_lintegral (g : SchwartzMap V ℂ) (F : V → ℂ)
    (hF : Continuous F) {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C) (x : V)
    (hRep : F x = ∫ y, g (x-y)*F y) :
    ENNReal.ofReal (‖F x‖^2) ≤ ENNReal.ofReal (∫ y : V, ‖g y‖) *
      ∫⁻ y : V, ‖g (x-y)‖ₑ * ENNReal.ofReal (‖F y‖^2) := by
  have hmp := (volume : Measure V).measurePreserving_sub_left x
  have hg := (hmp.integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).mpr
    (g.integrable (μ := (volume : Measure V)))
  have hI : Integrable (fun y : V => ‖g (x-y)‖*‖F y‖^2) := by
    refine (hg.norm.mul_const (C^2)).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((g.continuous.comp (continuous_const.sub continuous_id)).norm.mul
        (hF.norm.pow 2)).aestronglyMeasurable
    · change ‖‖g (x-y)‖*‖F y‖^2‖ ≤ ‖g (x-y)‖*C^2
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC y) 2) (norm_nonneg _)
  refine (ENNReal.ofReal_le_ofReal (reproduce_square g F hF hC x hRep)).trans_eq ?_
  rw [ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun y => mul_nonneg (norm_nonneg _) (sq_nonneg _))]
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm_eq_enorm]

end ConditionalPowers.WeightedSampling
