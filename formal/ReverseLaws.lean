import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# A finite jet witness for the two-chart argument

For the normalized transition germ `H = X + X^(k+2)`, the first
`2*k+2` Taylor coefficients of `H' * P - Q(H)` already determine whether
two polynomial vector fields of degree at most `k` agree. This gives the
specific nonzero minor used in the proof of the two-chart lemma.
-/

noncomputable section

open Polynomial

namespace ReverseLaws

/-- The transition germ with derivative one at the origin. -/
def test (k : ℕ) : ℝ[X] := X + X ^ (k + 2)

/-- Residual of the change-of-coordinate equation for polynomial fields. -/
def residual (H P Q : ℝ[X]) : ℝ[X] := derivative H * P - Q.comp H

private theorem expansion (Q T : ℝ[X]) :
    ∃ R, Q.comp (X + T) = Q + T * derivative Q + T ^ 2 * R := by
  induction Q using Polynomial.induction_on with
  | C a =>
    exact ⟨0, by simp⟩
  | add P Q hp hq =>
    obtain ⟨R, hr⟩ := hp
    obtain ⟨S, hs⟩ := hq
    refine ⟨R + S, ?_⟩
    rw [add_comp, map_add, hr, hs]
    ring
  | monomial n a h =>
    obtain ⟨R, hr⟩ := h
    refine ⟨derivative (C a * X ^ n) + (X + T) * R, ?_⟩
    rw [pow_succ, ← mul_assoc, mul_comp, X_comp, hr, derivative_mul (g := X),
      derivative_X]
    ring

private theorem decompose (k : ℕ) (P Q : ℝ[X]) :
    ∃ R, residual (test k) P Q =
      P - Q + (C ((k + 2 : ℕ) : ℝ) * P - X * derivative Q) * X ^ (k + 1)
        - R * X ^ ((k + 2) * 2) := by
  obtain ⟨R, hR⟩ := expansion Q (X ^ (k + 2))
  refine ⟨R, ?_⟩
  rw [residual, test, map_add, derivative_X, derivative_X_pow, hR, pow_mul,
    show k + 2 - 1 = k + 1 by omega, pow_succ X (k + 1)]
  ring

private lemma coeff_X_times_derivative (Q : ℝ[X]) (j : ℕ) :
    (X * derivative Q).coeff j = j * Q.coeff j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- The low band of the residual recovers `P - Q`.
In the next band the respective multipliers are `k+2` and `j`. -/
theorem band_coefficients {k j : ℕ} (hj : j ≤ k) (P Q : ℝ[X])
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k) :
    (residual (test k) P Q).coeff j = P.coeff j - Q.coeff j ∧
    (residual (test k) P Q).coeff (j + (k + 1)) =
      ((k + 2 : ℕ) : ℝ) * P.coeff j - j * Q.coeff j := by
  obtain ⟨R, hr⟩ := decompose k P Q
  rw [hr]
  constructor
  · simp only [coeff_sub, coeff_add, coeff_mul_X_pow',
      if_neg (by omega : ¬k + 1 ≤ j), if_neg (by omega : ¬(k + 2) * 2 ≤ j),
      add_zero, sub_zero]
  · rw [coeff_sub, coeff_add, coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega :
        P.natDegree < j + (k + 1)), coeff_eq_zero_of_natDegree_lt (by omega :
        Q.natDegree < j + (k + 1)), coeff_mul_X_pow, coeff_sub, coeff_C_mul,
        coeff_X_times_derivative, coeff_mul_X_pow',
        if_neg (by omega : ¬(k + 2) * 2 ≤ j + (k + 1))]
    ring


/-- No nonzero pair of vector fields of degree at most `k` can satisfy the
coordinate equation even through order `2*k+1` for the test germ. -/
theorem coefficient_witness {k : ℕ} (P Q : ℝ[X])
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k)
    (h : ∀ j ≤ 2 * k + 1, (residual (test k) P Q).coeff j = 0) :
    P = 0 ∧ Q = 0 := by
  have vanish (j : ℕ) : P.coeff j = 0 ∧ Q.coeff j = 0 := by
    by_cases hj : j ≤ k
    · obtain ⟨h₁, h₂⟩ := band_coefficients hj P Q hp hq
      have heq := sub_eq_zero.mp (h₁.symm.trans (h j (by omega)))
      have hm := sub_eq_zero.mp (h₂.symm.trans (h (j + (k + 1)) (by omega)))
      rw [heq] at hm
      have hne : ((k + 2 : ℕ) : ℝ) ≠ (j : ℝ) := by
        exact_mod_cast (show k + 2 ≠ j by omega)
      have hz : Q.coeff j = 0 := by
        by_contra hn
        exact hne (mul_right_cancel₀ hn hm)
      exact ⟨heq.trans hz, hz⟩
    · exact ⟨coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hj)),
        coeff_eq_zero_of_natDegree_lt (hq.trans_lt (lt_of_not_ge hj))⟩
  constructor
  · exact Polynomial.ext fun j => (vanish j).1.trans (coeff_zero j).symm
  · exact Polynomial.ext fun j => (vanish j).2.trans (coeff_zero j).symm

private lemma jet_value (P : ℝ[X]) (j : ℕ) :
    (derivative^[j] P).eval 0 = (j.factorial : ℝ) * P.coeff j := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

/-- The same witness for the actual derivatives at zero, with no assumption
that the coordinate equation holds beyond this single finite jet. -/
theorem jet_witness {k : ℕ} (P Q : ℝ[X])
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k)
    (h : ∀ j ≤ 2 * k + 1, (derivative^[j] (residual (test k) P Q)).eval 0 = 0) :
    P = 0 ∧ Q = 0 := by
  refine coefficient_witness P Q hp hq fun j hj => ?_
  have hz := h j hj
  rw [jet_value] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.factorial_ne_zero j)

/-- In particular the two spaces have no common nonzero polynomial field. -/
theorem polynomial_witness {k : ℕ} (P Q : ℝ[X])
    (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k)
    (h : derivative (test k) * P = Q.comp (test k)) :
    P = 0 ∧ Q = 0 := by
  apply coefficient_witness P Q hp hq
  intro j _
  rw [residual, h, sub_self, coeff_zero]

end ReverseLaws
