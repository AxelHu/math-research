import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Basic

/-!
# Cancelling the Frobenius part

For a polynomial of degree below p+s, the s-th ordinary derivative
has degree at most p-1-s. If this derivative vanishes, any root
of multiplicity at least s has multiplicity at least p.
-/

namespace HighDegree.Frobenius

open Polynomial

variable (K : Type*) [Field K] (p : ℕ) [CharP K p]

private theorem descending_ne {n s : ℕ} (hn : n < p) (hs : s ≤ n) :
    (n.descFactorial s : K) ≠ 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro h
    have hd := (CharP.cast_eq_zero_iff K p (n-s)).mp h
    have := Nat.le_of_dvd (by omega : 0 < n-s) hd
    omega

private theorem descending_zero {n s : ℕ} (hn : p ≤ n) (hs : n < p+s) :
    (n.descFactorial s : K) = 0 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : n < p + s
    · rw [ih h, mul_zero]
    · rw [show n-s=p by omega, CharP.cast_eq_zero K p, zero_mul]

variable {K}

theorem derivative_bound (f : K[X]) (s : ℕ) (h : f.natDegree < p+s) :
    (derivative^[s] f).natDegree ≤ p-1-s := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_iterate_derivative, nsmul_eq_mul]
  by_cases ht : n+s < p+s
  · rw [descending_zero K p (by omega : p ≤ n+s) ht, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n+s), mul_zero]

theorem gap_iff (f : K[X]) (s : ℕ) (h : f.natDegree < p+s) :
    derivative^[s] f = 0 ↔ ∀ n, s ≤ n → n < p → f.coeff n = 0 := by
  constructor
  · intro hz n hn hp
    have he := congrArg (fun g : K[X] => g.coeff (n-s)) hz
    change (derivative^[s] f).coeff (n-s) = (0 : K[X]).coeff (n-s) at he
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hn, nsmul_eq_mul, coeff_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (descending_ne K p hp hn)
  · intro hg
    ext n
    rw [coeff_iterate_derivative, nsmul_eq_mul, coeff_zero]
    by_cases ht : n+s < p
    · rw [hg _ (by omega) ht, mul_zero]
    by_cases he : n+s < p+s
    · rw [descending_zero K p (by omega : p ≤ n+s) he, zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n+s), mul_zero]

theorem translated (f : K[X]) (s : ℕ) (a : K) :
    derivative^[s] (f.comp (X + C a)) = (derivative^[s] f).comp (X + C a) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, derivative_comp, Function.iterate_succ_apply']
    simp

theorem multiplicity_jump (f : K[X]) (s : ℕ) (a : K)
    (zero : derivative^[s] f = 0)
    (high : X^s ∣ f.comp (X + C a)) : X^p ∣ f.comp (X + C a) := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  by_cases h : n < s
  · exact X_pow_dvd_iff.mp high n h
  have hsn : s ≤ n := by omega
  have hz : derivative^[s] (f.comp (X + C a)) = 0 := by
    rw [translated, zero, zero_comp]
  have he := congrArg (fun g : K[X] => g.coeff (n-s)) hz
  change (derivative^[s] (f.comp (X + C a))).coeff (n-s) = (0 : K[X]).coeff (n-s) at he
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hsn, nsmul_eq_mul, coeff_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (descending_ne K p hn hsn)

end HighDegree.Frobenius
