import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.SchwartzTranslation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem segment (f : SchwartzMap E ℝ) (x h : E) :
    ‖f (x+h)-f x‖ₑ ≤
      ∫⁻ t : ℝ in Ioc 0 1, ‖fderiv ℝ f (x+t • h)‖ₑ * ‖h‖ₑ := by
  let D := SchwartzMap.fderivCLM ℝ E ℝ f
  let v := fun t : ℝ => D (x+t • h) h
  have hv : Continuous v := by
    change Continuous (fun t : ℝ => (D (x+t • h)) h)
    fun_prop
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => f (x+t • h)) (v t) t := by
    have hd := (hasDerivAt_id t).smul_const h |>.const_add x
    simpa only [Function.id_def,one_smul,Function.comp_def,v,D,SchwartzMap.fderivCLM_apply] using
      (f.differentiable _).hasFDerivAt.comp_hasDerivAt t hd
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => hder t) (hv.intervalIntegrable _ _)
  simp only [one_smul,zero_smul,add_zero] at he
  rw [← he,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact (enorm_integral_le_lintegral_enorm v).trans (lintegral_mono fun t => by
    apply (ofReal_norm_eq_enorm _).symm.le.trans
    rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((D (x+t • h)).le_opNorm h))

/-- The full L¹ Lipschitz estimate for a Schwartz low-pass kernel, with its
actual integrable derivative; no abstract translation-modulus input. -/
theorem kernel (f : SchwartzMap E ℝ) (h : E) :
    (∫⁻ x, ‖f (x+h)-f x‖ₑ) ≤ (∫⁻ x, ‖fderiv ℝ f x‖ₑ)*‖h‖ₑ := by
  let D := SchwartzMap.fderivCLM ℝ E ℝ f
  have hm : Measurable (fun p : E × ℝ => ‖D (p.1+p.2 • h)‖ₑ*‖h‖ₑ) := by
    exact ((D.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))).measurable.enorm).mul measurable_const
  calc
    _ ≤ ∫⁻ x : E, ∫⁻ t : ℝ in Ioc 0 1, ‖D (x+t • h)‖ₑ * ‖h‖ₑ :=
      lintegral_mono fun x => segment f x h
    _ = ∫⁻ t : ℝ in Ioc 0 1, ∫⁻ x : E, ‖D (x+t • h)‖ₑ * ‖h‖ₑ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      have he (t : ℝ) : (∫⁻ x, ‖D (x+t • h)‖ₑ * ‖h‖ₑ) = (∫⁻ x, ‖D x‖ₑ) * ‖h‖ₑ := by
        rw [lintegral_mul_const' _ _ (by finiteness)]
        exact congrArg (· * ‖h‖ₑ) (lintegral_add_right_eq_self (fun x => ‖D x‖ₑ) _)
      simp_rw [he]
      simp [D, SchwartzMap.fderivCLM_apply]

theorem derivative_finite (f : SchwartzMap E ℝ) : (∫⁻ x, ‖fderiv ℝ f x‖ₑ) < ⊤ :=
  (SchwartzMap.fderivCLM ℝ E ℝ f).integrable.hasFiniteIntegral
end ConditionalPowers.SchwartzTranslation
