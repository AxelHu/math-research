import SpectralThresholds.Predict
import SpectralThresholds.Round

/-! Summing the nine-symbol error over the time coordinate. -/

noncomputable section
namespace SpectralThresholds
open Finset

variable {I : Type*} [Fintype I] {b : ℕ} {u h g : I → ℂ}

def innovation (h g : ℂ) (s : SymbolPair) : ℂ := h + symbolValue s - g

lemma innovation_expectation (u h g : ℂ) :
    ∑ s, (symbolMass (u-h) s : ℂ) * innovation h g s = u-g := by
  have ht : ∑ s, (symbolMass (u-h) s : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, symbol_total, Complex.ofReal_one]
  simp only [innovation, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    ht, one_mul, rounding_mean]
  ring

theorem update_bounds
    (hp : ∑ t, ‖u t-h t‖ ≤ 2*(b:ℝ) * ∑ t, ‖u t-g t‖^2) :
    (∑ t, (1 - symbolMass (u t-h t) (0,0))) ≤
       Real.sqrt 2 * b * ∑ t, ‖u t-g t‖^2 ∧
    (∑ t, ∑ s, symbolMass (u t-h t) s * ‖innovation (h t) (g t) s‖^2) ≤
       (1 + 4 * Real.sqrt 2 * b) * ∑ t, ‖u t-g t‖^2 := by
  constructor
  · have ht := sum_le_sum (s := univ) (fun t _ => rounding_sparse (u t-h t))
    rw [← mul_sum] at ht
    linarith only [ht, mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg 2)]
  · have he (t) : ∑ s, symbolMass (u t-h t) s * ‖innovation (h t) (g t) s‖^2 ≤
        ‖u t-g t‖^2 + 2 * Real.sqrt 2 * ‖u t-h t‖ := by
      have hr := rounding_bound (u t-h t) (g t-h t)
      have hw (s) : innovation (h t) (g t) s = symbolValue s - (g t-h t) := by
        unfold innovation
        ring
      simp only [hw, sub_sub_sub_cancel_right] at *
      exact hr
    have ht := sum_le_sum (s := univ) (fun t _ => he t)
    rw [sum_add_distrib, ← mul_sum] at ht
    linarith only [ht, mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg 2)]

end SpectralThresholds
