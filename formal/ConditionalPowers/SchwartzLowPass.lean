import ConditionalPowers.SchwartzTranslation
import ConditionalPowers.BandDeletion
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.SchwartzLowPass
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

def kernel (φ : V → ℝ) (a : ℝ) (x : V) : ℝ := a^Module.finrank ℝ V * φ (a • x)
def smooth (φ : V → ℝ) (a : ℝ) (μ : Measure V) (x : V) : ℝ := ∫ y, kernel φ a (x-y) ∂μ

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem continuous_kernel (φ : SchwartzMap V ℝ) (a : ℝ) : Continuous (kernel φ a) :=
  continuous_const.mul (φ.continuous.comp (continuous_const.smul continuous_id))

theorem kernel_integrable (φ : SchwartzMap V ℝ) {a : ℝ} (ha : 0<a) :
    Integrable (kernel φ a) volume :=
  ((integrable_comp_smul_iff volume _ ha.ne').mpr φ.integrable).const_mul _

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem kernel_bound (φ : SchwartzMap V ℝ) (a : ℝ) (ha : 0≤a) (x : V) :
    ‖kernel φ a x‖ ≤ a^Module.finrank ℝ V * SchwartzMap.seminorm ℝ 0 0 φ := by
  rw [kernel,norm_mul,Real.norm_of_nonneg (pow_nonneg ha _)]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (pow_nonneg ha _)

theorem test_change (φ u : V→ℝ) {a : ℝ} (ha : 0<a) (x : V) :
    (∫ y, u y * kernel φ a (y-x)) = ∫ z, u (x+a⁻¹ • z)*φ z := by
  let f : V → ℝ := fun z => u (x+a⁻¹ • z)*φ z
  have e (y : V) : u y * kernel φ a (y-x) = a^Module.finrank ℝ V * f (a • (y + -x)) := by
    rw [kernel]; simp only [f,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    rw [show x+(y+ -x)=y by abel, sub_eq_add_neg]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_add_right_eq_self (fun y : V => f (a • y)) (-x),
    Measure.integral_comp_smul_of_nonneg volume f a (hR:=ha.le), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

theorem integrated_product (φ : SchwartzMap V ℝ) (u : V→ℝ) (hu : Continuous u)
    (B : ℝ) (hB : ∀ x, ‖u x‖ ≤ B) (μ : Measure V) [IsFiniteMeasure μ] {a : ℝ} (ha : 0<a) :
    Integrable (fun p : V×V => u p.2 * kernel φ a (p.2-p.1)) (μ.prod volume) := by
  let g := fun p : V×V => u p.2 * kernel φ a (p.2-p.1)
  have hgm : Continuous g := (hu.comp continuous_snd).mul ((continuous_kernel φ a).comp (continuous_snd.sub continuous_fst))
  apply (integrable_prod_iff hgm.aestronglyMeasurable).mpr
  have hK (x : V) : Integrable (fun y => kernel φ a (y-x)) volume :=
    (kernel_integrable φ ha).comp_sub_right x
  refine ⟨Eventually.of_forall (fun x => (hK x).bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hB)),?_⟩
  let B' := B * ∫ z, ‖kernel φ a z‖
  apply Integrable.of_bound (hgm.measurable.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) B'
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫ y, B*‖kernel φ a (y-x)‖ := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hK x).norm.const_mul _) (Eventually.of_forall fun y => by
        change ‖u y*kernel φ a (y-x)‖ ≤ _
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    _ = B' := by
      rw [integral_const_mul]
      exact congrArg (B * ·) (integral_sub_right_eq_self (fun y => ‖kernel φ a y‖) x)

theorem dual (φ : SchwartzMap V ℝ) (μ : Measure V) [IsFiniteMeasure μ] {a : ℝ} (ha : 0<a)
    (u : V→ℝ) (hu : Continuous u) (B : ℝ) (hB : ∀ x,‖u x‖≤B) :
    (∫ x, u x * smooth φ a μ x) = ∫ y, ∫ z, u (y+a⁻¹ • z)*φ z ∂volume ∂μ := by
  have hg := integrated_product φ u hu B hB μ ha
  calc
    _ = ∫ x, ∫ y, u x*kernel φ a (x-y) ∂μ ∂volume := by
      simp only [smooth, integral_const_mul]
    _ = ∫ y, ∫ x, u x*kernel φ a (x-y) ∂volume ∂μ := by
      exact (integral_integral_swap hg).symm
    _ = _ := integral_congr_ae (Eventually.of_forall (test_change φ u ha))

end ConditionalPowers.SchwartzLowPass
