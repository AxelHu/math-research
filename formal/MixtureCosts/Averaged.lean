import MixtureCosts.Profile
import Mathlib.Tactic.Positivity

/-! Integration of the common correction for a probability law with a one-sided tail bound. -/

noncomputable section
namespace MixtureCosts

open Real Finset MeasureTheory Set

variable {ι : Type*} [Fintype ι]
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem kernel_moment_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : 0 ≤ u) : Integrable (kernel u) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (kernel_continuous u).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
    exact kernel_le hu _

theorem average_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 ≤ u)
    (v h : ℝ) :
    kernel u (v - h) * (∫ x, kernel u x ∂μ) ≤ ∫ x, kernel u (v - x - h) ∂μ := by
  simp_rw [sub_right_comm v _ h]
  rw [← integral_const_mul]
  exact integral_mono ((kernel_moment_integrable μ hu).const_mul _)
    (integrable_kernel μ hu _) (fun x => kernel_shift hu _ x)

theorem average_correction (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 ≤ u)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h : ι → ℝ) (v : ℝ) :
    correction u w h v * (∫ x, kernel u x ∂μ) ≤ ∫ x, correction u w h (v - x) ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono ((kernel_moment_integrable μ hu).const_mul _)
    (integrable_shared μ hu hw hw1 h v) (fun x => correction_shift hu hw h v x)

theorem average_step {u A : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A)
    (tail : ∀ y : ℝ, y ≤ 0 → μ.real (Iio y) ≤ A * (∫ x, kernel u x ∂μ) * exp (u * y))
    (v h : ℝ) :
    before v h ≤ (∫ x, before (v - x) h ∂μ) + A * (∫ x, kernel u (v - x - h) ∂μ) := by
  by_cases e : v ≤ h
  · rw [shift_step, before, if_pos e]
    have t := tail (v - h) (sub_nonpos.mpr e)
    have k : kernel u (v - h) = exp (u * (v - h)) := by
      rw [kernel, abs_of_nonpos (sub_nonpos.mpr e), neg_mul_neg]
    have b := mul_le_mul_of_nonneg_left (average_kernel μ hu v h) hA
    rw [k] at b
    linarith
  · rw [before, if_neg e]
    refine add_nonneg (integral_nonneg fun x => ?_)
      (mul_nonneg hA (integral_nonneg fun x => (kernel_pos _ _).le))
    unfold before
    split <;> simp

theorem average_profile {u A B : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (tail : ∀ y : ℝ, y ≤ 0 → μ.real (Iio y) ≤ A * (∫ x, kernel u x ∂μ) * exp (u * y))
    (scale : 1 ≤ B * (∫ x, kernel u x ∂μ))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (h : ι → ℝ) (i : ι) (v : ℝ) :
    before v (h i) + correction u w h v ≤ ∫ x, profile u A B w h i (v - x) ∂μ := by
  have step : Integrable (fun x => before (v-x) (h i)) μ := by
    rw [before_as_indicator]
    exact (integrable_const _).indicator measurableSet_Ici
  have term : Integrable (fun x => A * kernel u (v-x-h i)) μ := by
    simp_rw [sub_right_comm v _ (h i)]
    exact (integrable_kernel μ hu _).const_mul _
  have shared := (integrable_shared μ hu hw hw1 h v).const_mul B
  have first : Integrable (fun x => before (v-x) (h i) + A * kernel u (v-x-h i)) μ :=
    step.add term
  unfold profile
  rw [integral_add first shared, integral_add step term, integral_const_mul,
      integral_const_mul]
  refine add_le_add (average_step hu hA tail v (h i)) ?_
  have s := mul_le_mul_of_nonneg_left scale (correction_nonneg u hw h v)
  have c := mul_le_mul_of_nonneg_left (average_correction μ hu hw hw1 h v) hB
  linarith

theorem corrected_average {u A B : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (tail : ∀ y : ℝ, y ≤ 0 → μ.real (Iio y) ≤ A * (∫ x, kernel u x ∂μ) * exp (u * y))
    (scale : 1 ≤ B * (∫ x, kernel u x ∂μ)) {w h a : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1) (v : ℝ)
    (bound : ∀ i, a i ≤ w i * exp (h i - v)) :
    1 ≤ ∑ i, a i * (∫ x, profile u A B w h i (v - x) ∂μ) := by
  refine (cover hu1 hw ha1 bound).trans (sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (average_profile hu hA hB tail scale hw hw1 h i v) (ha i)

end MixtureCosts
