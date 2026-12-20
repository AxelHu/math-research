import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Finite compensation for the actual scalar observations. -/

namespace EarlySaturation

open Finset

/-- Column sum at a given base, with arbitrary finite columns. -/
def value (I : Finset ℕ) (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ I, x ^ i * f i

/-- Convolution with the indicator of a set of nonnegative old shifts. -/
def hits (I E : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ e ∈ E, ∑ i ∈ I, if i + e = j then f i else 0

theorem weighted_hits (I E : Finset ℕ) (x : ℝ) (f : ℕ → ℝ)
    (fits : ∀ i ∈ I, f i ≠ 0 → ∀ e ∈ E, i + e ∈ I) :
    value I x (hits I E f) = (∑ e ∈ E, x ^ e) * value I x f := by
  unfold value hits
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases h : f i = 0
  · simp [h]
  rw [Finset.sum_eq_single_of_mem (i + e) (fits i hi h e he)]
  · simp only [if_true, pow_add]
    ring
  · intro j _ hj
    simp [Ne.symm hj]

theorem value_sub (I : Finset ℕ) (x : ℝ) (f g : ℕ → ℝ) :
    value I x (fun i => f i - g i) = value I x f - value I x g := by
  simp [value, mul_sub, Finset.sum_sub_distrib]

/-- The scalar equation is evaluated before any carrying in the number base.
Columns may be numbered starting at one. -/
theorem exact_observation (I E : Finset ℕ) (x : ℝ)
    (a c prev a₀ c₀ prev₀ ξ : ℕ → ℝ)
    (delta : ∀ i, ξ i = c i + prev i - (c₀ i + prev₀ i))
    (comp : ∀ i, a i = a₀ i - hits I E ξ i)
    (fits : ∀ i ∈ I, ξ i ≠ 0 → ∀ e ∈ E, i + e ∈ I) :
    value I x a + (∑ e ∈ E, x ^ e) * (value I x c + value I x prev)
      = value I x a₀ + (∑ e ∈ E, x ^ e) * (value I x c₀ + value I x prev₀) := by
  have hv : value I x ξ =
      value I x c + value I x prev - (value I x c₀ + value I x prev₀) := by
    simp [value, delta, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : a = fun i => a₀ i - hits I E ξ i := funext comp
  rw [ha, value_sub, weighted_hits I E x ξ fits, hv]
  ring

end EarlySaturation
