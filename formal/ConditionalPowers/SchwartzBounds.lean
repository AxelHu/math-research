import ConditionalPowers.SchwartzLowPass
import ConditionalPowers.TaylorSmoothing
import Mathlib.Tactic
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ConditionalPowers.SchwartzBounds
open SchwartzLowPass
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

theorem smooth_integrable (φ : SchwartzMap V ℝ) (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0<a) : Integrable (smooth φ a μ) volume := by
  have H := (integrated_product φ (fun _ => 1) continuous_const 1 (by simp) μ ha).swap
  exact H.integral_prod_left.congr (Eventually.of_forall fun x => by simp [smooth])

omit [FiniteDimensional ℝ V] in
theorem kernel_int (φ : SchwartzMap V ℝ) (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0<a) (x : V) :
    Integrable (fun y => kernel φ a (x-y)) μ :=
  Integrable.of_bound (((continuous_kernel φ a).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    _ (Eventually.of_forall fun _ => kernel_bound φ a ha.le _)

omit [FiniteDimensional ℝ V] in
theorem sup (φ : SchwartzMap V ℝ) (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0<a) (x : V) :
    ‖smooth φ a μ x‖ ≤ (μ.real univ * SchwartzMap.seminorm ℝ 0 0 φ) * a^Module.finrank ℝ V := by
  calc
    _ ≤ ∫ y, ‖kernel φ a (x-y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _y : V, a^Module.finrank ℝ V*SchwartzMap.seminorm ℝ 0 0 φ ∂μ :=
      integral_mono (kernel_int φ μ ha x).norm (integrable_const _) (fun _ => kernel_bound _ _ ha.le _)
    _ = _ := by rw [integral_const,smul_eq_mul]; ring

theorem kernel_shift (φ : SchwartzMap V ℝ) {a : ℝ} (ha : 0<a) (h : V) :
    (∫⁻ x, ‖kernel φ a (x+h)-kernel φ a x‖ₑ) ≤
      ((∫⁻ x, ‖fderiv ℝ φ x‖ₑ) * ENNReal.ofReal a)*‖h‖ₑ := by
  let H := fun z : V => φ (z+a • h)-φ z
  have hK : Integrable (fun x => kernel φ a (x+h)-kernel φ a x) volume :=
    ((kernel_integrable φ ha).comp_add_right h).sub (kernel_integrable φ ha)
  have hH : Integrable H volume := (φ.integrable.comp_add_right _).sub φ.integrable
  have he : (∫ x, ‖kernel φ a (x+h)-kernel φ a x‖) = ∫ z, ‖H z‖ := by
    have hp (x : V) : ‖kernel φ a (x+h)-kernel φ a x‖ = a^Module.finrank ℝ V * ‖H (a • x)‖ := by
      simp only [kernel,H,smul_add,← mul_sub,norm_mul,Real.norm_of_nonneg (pow_nonneg ha.le _)]
    simp_rw [hp]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun z => ‖H z‖) a
      (hR:=ha.le),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]
  rw [← ofReal_integral_norm_eq_lintegral_enorm hK, he,ofReal_integral_norm_eq_lintegral_enorm hH]
  have Hs := SchwartzTranslation.kernel φ (a • h)
  calc
    _ ≤ _ := Hs
    _ = _ := by rw [enorm_smul,Real.enorm_of_nonneg ha.le,mul_assoc]

theorem shifted (φ : SchwartzMap V ℝ) (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0<a) (h : V) :
    (∫⁻ x, ‖smooth φ a μ (x+h)-smooth φ a μ x‖ₑ) ≤
      (((∫⁻ z, ‖fderiv ℝ φ z‖ₑ) * ENNReal.ofReal a) * ‖h‖ₑ)*μ univ := by
  let F := fun y : V => y-h
  have hI (x : V) : Integrable (fun y => kernel φ a (x-F y)) μ :=
    Integrable.of_bound (((continuous_kernel φ a).comp (continuous_const.sub (continuous_id.sub continuous_const))).aestronglyMeasurable)
      _ (Eventually.of_forall fun _ => kernel_bound φ a ha.le _)
  have H := TaylorSmoothing.smoothed_perturbation_le μ volume (kernel φ a) (continuous_kernel φ a).measurable
    F id (measurable_id.sub measurable_const) measurable_id hI (kernel_int φ μ ha) _ ‖h‖ₑ
    (fun y => by simp [F]) (fun u => kernel_shift φ ha u)
  have he (x : V) : TaylorSmoothing.smoothed μ (kernel φ a) F x = smooth φ a μ (x+h) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => congrArg (kernel φ a) (show x-(y-h) = x+h-y by abel)
  simpa only [he] using H

end ConditionalPowers.SchwartzBounds
