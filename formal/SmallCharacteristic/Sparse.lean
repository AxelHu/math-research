import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
open Polynomial

/-! Extracting the two permitted exponent classes from Hasse derivatives. -/

namespace SmallCharacteristic.Sparse

variable {K : Type*} [Field K] [Infinite K] {p a s : ℕ}

/-- In the presence of a power factor, Hasse derivatives below the
power act only on the other factor. -/
theorem power_zero [ExpChar K p] (hs : s = p ^ a)
    (F : K[X]) {j : ℕ} (hpos : 0 < j) (hj : j < s) :
    hasseDeriv j (F ^ s) = 0 := by
  subst s
  have hd : ¬ p ^ a ∣ j := fun h => (Nat.le_of_dvd hpos h).not_gt hj
  apply Polynomial.funext
  intro r
  rw [← taylor_coeff, taylor_pow, ← map_iterateFrobenius_expand p, coeff_map,
    coeff_expand (hpos.trans hj), if_neg hd, map_zero, eval_zero]

theorem power_factor [ExpChar K p] (hs : s = p ^ a)
    (F G : K[X]) {j : ℕ} (hj : j < s) :
    hasseDeriv j (F ^ s * G) = F ^ s * hasseDeriv j G := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single 0]
  · simp only [hasseDeriv_zero', tsub_zero]
  · intro i hi hn
    rw [power_zero hs F (Nat.pos_of_ne_zero hn) (by
      have := Finset.mem_range.mp hi
      omega), zero_mul]
  · simp

theorem binomial_low [ExpChar K p] (hs : s = p ^ a) (hpos : 0 < s) (n : ℕ) :
    (n.choose (n % s) : K) = 1 := by
  let r := n % s
  have hr : r < s := Nat.mod_lt n hpos
  have hrn : r ≤ n := Nat.mod_le n s
  have e : (X : K[X]) ^ n = (X ^ ((n - r) / s)) ^ s * X ^ r := by
    rw [← pow_mul, ← pow_add, Nat.div_mul_cancel (Nat.dvd_sub_mod n), Nat.sub_add_cancel hrn]
  have hx : hasseDeriv r ((X : K[X]) ^ r) = 1 := by
    simpa only [natDegree_X_pow, leadingCoeff_X_pow, map_one] using
      (hasseDeriv_natDegree_eq_C ((X : K[X]) ^ r))
  have h := congrArg (fun F : K[X] => (hasseDeriv r F).coeff (n - r)) e
  dsimp only at h
  rw [hasseDeriv_coeff, Nat.sub_add_cancel hrn, coeff_X_pow, if_pos rfl,
    mul_one, power_factor hs _ _ hr, hx, mul_one, ← pow_mul,
    Nat.div_mul_cancel (Nat.dvd_sub_mod n), coeff_X_pow, if_pos rfl] at h
  exact h

theorem support [ExpChar K p] (hs : s = p ^ a) (hpos : 0 < s)
    {F : K[X]} (hz : ∀ j, 2 ≤ j → j < s → hasseDeriv j F = 0)
    {n : ℕ} (hn : F.coeff n ≠ 0) : n % s ≤ 1 := by
  by_contra! hr
  have h := congrArg (fun G : K[X] => G.coeff (n - n % s))
    (hz (n % s) hr (Nat.mod_lt n hpos))
  dsimp only at h
  rw [hasseDeriv_coeff, Nat.sub_add_cancel (Nat.mod_le n s),
      binomial_low hs hpos, one_mul, coeff_zero] at h
  exact hn h

/-- A full multiplicity bound for a determinant factor when another
factor has nonzero constant term. -/
theorem order_congruence {m : ℕ} (hpos : 2 ≤ s)
    (h : ((s - 1) * m) % s ≤ 1) :
    m % s = 0 ∨ m % s = s - 1 := by
  have hv : (((s - 1) * m) % s + m % s) % s = 0 := by
    rw [Nat.add_mod_mod, Nat.mod_add_mod, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega),
      Nat.mul_mod_right]
  have hm := Nat.mod_lt m (show 0 < s by omega)
  rcases lt_or_ge (((s - 1) * m) % s + m % s) s with hl | hg
  · rw [Nat.mod_eq_of_lt hl] at hv
    omega
  · omega

theorem local_multiplicity [ExpChar K p] (hs : s = p ^ a) (hs2 : 2 ≤ s)
    {D E G : K[X]} {m : ℕ} (hd : D = X ^ m * E)
    (he : E.coeff 0 ≠ 0) (hg : G.coeff 0 ≠ 0)
    (hz : ∀ j, 2 ≤ j → j < s → hasseDeriv j (D ^ (s - 1) * G) = 0) :
    m % s = 0 ∨ m % s = s - 1 := by
  apply order_congruence hs2
  apply support hs (by omega) hz
  rw [hd, mul_pow, ← pow_mul, Nat.mul_comm m, mul_assoc, coeff_X_pow_mul',
    if_pos (le_refl _), Nat.sub_self]
  simp only [coeff_zero_eq_eval_zero, eval_mul, eval_pow] at he hg ⊢
  exact mul_ne_zero (pow_ne_zero _ he) hg

end SmallCharacteristic.Sparse
