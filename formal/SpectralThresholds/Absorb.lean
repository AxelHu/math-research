import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted absorption for the prediction errors, indexing the initial
predictor by zero. A positive terminal term is retained in the finite estimate. -/

noncomputable section
namespace SpectralThresholds
open Finset

theorem weighted_absorption
    {a r ε : ℕ → ℝ} {D θ : ℝ} (hD : 0 ≤ D) (ht : 2 * D * θ ≤ 1)
    (ha : ∀ j, 0 ≤ a j) (hr : ∀ j, 0 ≤ r j)
    (hstep : ∀ j, a (j+1) ≤ D * a j)
    (hrec : ∀ j, r (j+1) ≤ 2 * ε j + θ * r j) (n : ℕ) :
    (∑ j ∈ range n, a j * r j) + 2 * a n * r n ≤
      2 * a 0 * r 0 + 4 * D * ∑ j ∈ range n, a j * ε j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have h₁ := mul_le_mul_of_nonneg_right (hstep n) (hr (n+1))
    have h₂ := mul_le_mul_of_nonneg_left (hrec n) (mul_nonneg hD (ha n))
    have h₃ := mul_le_mul_of_nonneg_right ht (mul_nonneg (ha n) (hr n))
    linarith only [ih,h₁,h₂,h₃]

end SpectralThresholds
