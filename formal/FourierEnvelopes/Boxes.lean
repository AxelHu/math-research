import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-!
# Rectangular increments on a single product grid

The maximum of a finite set of absolute increments is estimated directly
by summing their moment bounds. The number of rectangles does not occur
in the bound once a marginal controls the largest mass.
-/

namespace FourierEnvelopes

noncomputable section
open Finset MeasureTheory

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
variable {a : I → ℝ} {r C : ℝ}

theorem rectangle_mass (p : ℕ) (ha : ∀ i, 0 ≤ a i) (hr : 0 ≤ r)
    (hm : ∀ i, a i ≤ r) (ht : ∑ i, a i ≤ 1) :
    ∑ i, (a i)^(p+1) ≤ r^p := by
  calc
    _ ≤ ∑ i, r^p * a i := by
      refine sum_le_sum fun i _ => ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i) (hm i) _) (ha i)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg hr _) ht

theorem rectangle_maximum (p : ℕ) (ha : ∀ i, 0 ≤ a i) (hr : 0 ≤ r)
    (hm : ∀ i, a i ≤ r) (ht : ∑ i, a i ≤ 1) (hC : 0 ≤ C)
    {Y : I → Ω → ℂ} {F : Ω → ℝ}
    (hY : ∀ i, Integrable (fun x => ‖Y i x‖^(2*(p+1))) μ)
    (hF : Integrable (fun x => F x^(2*(p+1))) μ)
    (hmax : ∀ x, ∃ i, F x = ‖Y i x‖)
    (hE : ∀ i, ∫ x, ‖Y i x‖^(2*(p+1)) ∂μ ≤ C*(a i)^(p+1)) :
    ∫ x, F x^(2*(p+1)) ∂μ ≤ C*r^p := by
  calc
    _ ≤ ∫ x, ∑ i, ‖Y i x‖^(2*(p+1)) ∂μ := by
      apply integral_mono hF (integrable_finset_sum _ (fun i _ => hY i))
      intro x
      obtain ⟨i, hi⟩ := hmax x
      dsimp only
      rw [hi]
      exact single_le_sum (f := fun j => ‖Y j x‖^(2*(p+1)))
        (fun _ _ => pow_nonneg (norm_nonneg _) _) (mem_univ i)
    _ ≤ ∑ i, C*(a i)^(p+1) := by
      rw [integral_finset_sum _ (fun i _ => hY i)]
      exact sum_le_sum fun i _ => hE i
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (rectangle_mass p ha hr hm ht) hC

end
end FourierEnvelopes
