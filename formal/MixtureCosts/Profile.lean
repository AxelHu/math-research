import MixtureCosts.Compensation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The cutoff with a shared correction, averaged over a random shift.
Only the left tail of the shift law is needed. -/
noncomputable section
namespace MixtureCosts

open Real Finset MeasureTheory Set

variable {ι : Type*} [Fintype ι]

def profile (u A B : ℝ) (w h : ι → ℝ) (i : ι) (v : ℝ) : ℝ :=
  before v (h i) + A * kernel u (v - h i) + B * correction u w h v

theorem kernel_continuous (u : ℝ) : Continuous (kernel u) := by
  unfold kernel
  fun_prop

theorem correction_continuous (u : ℝ) (w h : ι → ℝ) :
    Continuous (correction u w h) := by
  have := kernel_continuous u
  exact continuous_finset_sum _ fun i _ =>
    continuous_const.mul (this.comp (continuous_id.sub continuous_const))

theorem correction_le {u : ℝ} (hu : 0 ≤ u) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (h : ι → ℝ) (v : ℝ) : correction u w h v ≤ 1 :=
  (sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (kernel_le hu (v-h i))).trans_eq hw1

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem integrable_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 ≤ u)
    (v : ℝ) : Integrable (fun x => kernel u (v-x)) μ := by
  refine Integrable.mono' (integrable_const (1:ℝ))
    ((kernel_continuous u).comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
    exact kernel_le hu _

theorem integrable_shared (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 ≤ u)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h : ι → ℝ) (v : ℝ) :
    Integrable (fun x => correction u w h (v-x)) μ := by
  refine Integrable.mono' (integrable_const (1:ℝ))
    ((correction_continuous u w h).comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (correction_nonneg u hw _ _)]
    exact correction_le hu hw hw1 _ _

theorem before_as_indicator (v h : ℝ) :
    (fun x => before (v-x) h) = (Ici (v-h)).indicator (fun _ => (1:ℝ)) := by
  ext x
  simp only [before, indicator, Set.mem_Ici]
  split_ifs <;> linarith

theorem shift_step (μ : Measure ℝ) [IsProbabilityMeasure μ] (v h : ℝ) :
    (∫ x, before (v-x) h ∂μ) = 1 - μ.real (Iio (v-h)) := by
  rw [before_as_indicator, integral_indicator measurableSet_Ici, setIntegral_const,
    smul_eq_mul, mul_one, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]

end MixtureCosts
