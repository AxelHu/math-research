import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

/-! The alternative at the exceptional exponent has zero coefficient
in every non-prime field of characteristic three. -/

namespace TraceSwitching
open Polynomial
variable {F : Type*} [Field F]

theorem missing (W : F[X]) (p q a b : F) (r : ℕ) :
    ((expand F 9 W * (C p * X^6 + C q)) * (C a * X + C b)^2).coeff (9*r+5) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have h := Finset.mem_antidiagonal.mp hij
  by_cases h₂ : 2 < ij.2
  · rw [show (C a * X + C b)^2 =
        C a^2 * X^2 + (C a * C b + C a * C b) * X^1 + C b^2 by ring]
    rw [← map_pow, ← map_mul, ← map_add, ← map_pow]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C, if_neg (show ij.2 ≠ 1 by omega),
      if_neg (show ij.2 ≠ 2 by omega), if_neg (show ij.2 ≠ 0 by omega), add_zero, mul_zero]
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_X_pow', mul_comm _ (C q), coeff_C_mul,
    coeff_expand (by decide : 0 < 9), if_neg (show ¬9 ∣ ij.1 by omega), mul_zero, add_zero]
  split
  · rw [mul_comm _ (C p), coeff_C_mul, coeff_expand (by decide : 0 < 9),
      if_neg (show ¬9 ∣ ij.1-6 by omega), mul_zero, zero_mul]
  · rw [zero_mul]

variable [CharP F 3]

theorem tied_coefficient (a b c d : F) (h : ℕ) (large : 4 ≤ h) (digit : h % 9 = 4)
    (perm : a*d+b*c = 0) :
    ((C a * X + C b)^(h-1) * (C c * X + C d)^(h+1)).coeff (h+1) = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, h = 9*r+4 := ⟨h/9, by omega⟩
  let P : F[X] := C a*X+C b
  let Q : F[X] := C c*X+C d
  let u := a*c
  let v := b*d
  have e : P*Q = C u * X^2 + C v := by
    have z : C a * C d + C b * C c = (0 : F[X]) := by
      rw [← map_mul, ← map_mul, ← map_add, perm, map_zero]
    unfold P Q u v
    rw [map_mul, map_mul]
    calc
      _ = C a * C c * X^2 + C b * C d + (C a * C d + C b * C c)*X := by ring
      _ = _ := by rw [z, zero_mul, add_zero]
  have e₃ : (P*Q)^3 = C (u^3)*X^6+C (v^3) := by
    rw [e, add_pow_char, mul_pow, map_pow, map_pow, ← pow_mul]
  have e₉ : (P*Q)^9 = expand F 9 (C (u^9)*X^2+C (v^9)) := by
    have hv := add_pow_char_pow (C u * X^2) (C v) 3 2
    rw [e, show (9:ℕ) = 3^2 from rfl, hv, mul_pow, map_add,
      map_mul (expand F (3^2)), map_pow (expand F (3^2)), expand_X, expand_C,
      expand_C, map_pow, map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
  change (P^(h-1) * Q^(h+1)).coeff (h+1) = 0
  have num : h-1 = 9*r+3 := by omega
  have num' : h+1 = 9*r+5 := by omega
  have t : P^(h-1) * Q^(h+1) = (((P*Q)^9)^r * (P*Q)^3) * Q^2 := by
    rw [← pow_mul, ← pow_add, ← num, mul_pow, mul_assoc, ← pow_add,
      show h-1+2 = h+1 by omega]
  rw [t, e₉, e₃, ← map_pow, num']
  exact missing _ _ _ _ _ _

theorem ternary_digit (s : ℕ) : (3^(s+2)-1)/2 % 9 = 4 ∧ 4 ≤ (3^(s+2)-1)/2 := by
  have podd : ∃ n, (3 : ℕ)^s = 2*n+1 := by
    induction s with
    | zero => exact ⟨0,rfl⟩
    | succ s ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨3*n+1, by rw [pow_succ, hn]; omega⟩
  obtain ⟨n,hn⟩ := podd
  rw [pow_add, hn, show (3:ℕ)^2 = 9 by rfl]
  omega

end TraceSwitching
