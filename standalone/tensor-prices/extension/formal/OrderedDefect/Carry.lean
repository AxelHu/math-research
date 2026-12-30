module

public import OrderedDefect.Forms
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# The binomial carry

The coefficient of degree p in (1+T)ⁿ is the next base-p digit for
n < 2p. Splitting n as a sum of two digits extracts a leading factor
from the first digit and leaves exactly p−1 affine factors.
-/

namespace OrderedPhases.Defect

open Finset

variable {p : ℕ} [Fact p.Prime]

def carry (y z : ZMod p) : ℤ := ↑((y.val + z.val) / p)

lemma digit_add (y z : ZMod p) :
    (y.val : ℤ) + z.val = (y+z).val + (p : ℤ) * carry y z := by
  rw [carry, ZMod.val_add]
  exact_mod_cast (Nat.mod_add_div (y.val+z.val) p).symm

lemma cast_choose (n k : ℕ) (hk : k < p) :
    (n.choose k : ZMod p) = falling k 1 (n : ZMod p) / (k.factorial : ℕ) := by
  by_cases h : k ≤ n
  · have hfac : (k.factorial : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, (Fact.out : p.Prime).dvd_factorial]
      exact not_le.mpr hk
    rw [eq_div_iff hfac, mul_comm, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod, falling]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub ((mem_range.mp hi).le.trans h), one_mul]
  · have hn : n ∈ range k := mem_range.mpr (by omega)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, falling,
      prod_eq_zero hn (by rw [one_mul, sub_self]), zero_div]

lemma choose_carry (y z : ZMod p) :
    ((y.val+z.val).choose p : ZMod p) = (carry y z : ZMod p) := by
  have hp := (Fact.out : p.Prime).pos
  rw [carry, Int.cast_natCast]
  by_cases h : y.val + z.val < p
  · rw [Nat.choose_eq_zero_of_lt h, Nat.div_eq_of_lt h]
  let k := y.val+z.val-p
  have hk : k < p := by
    have hy := y.val_lt
    have hz := z.val_lt
    unfold k
    omega
  rw [show y.val+z.val = p+k by unfold k; omega, Nat.choose_symm_add,
    cast_choose (p+k) k hk, Nat.cast_add, CharP.cast_eq_zero (ZMod p) p, zero_add,
    ← cast_choose k k hk, Nat.choose_self, Nat.add_div_left _ hp, Nat.div_eq_of_lt hk]

lemma falling_succ (k : ℕ) (y : ZMod p) :
    falling (k+1) 1 y = y * falling k 1 (y-1) := by
  rw [falling, prod_range_succ', falling, Nat.cast_zero, mul_zero, sub_zero, mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_succ]
  ring

lemma interior_sum {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 0 < n)
    (f : ℕ → R) (h0 : f 0 = 0) (hn' : f n = 0) :
    ∑ i ∈ range (n+1), f i = ∑ i ∈ range (n-1), f (i+1) := by
  rw [sum_range_succ, hn', add_zero, ← Nat.sub_add_cancel hn, sum_range_succ', h0, add_zero]
  simp

lemma carry_kernel (y z : ZMod p) : (carry y z : ZMod p) = y * kernel 1 y z := by
  rw [← choose_carry, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => y.val.choose i * z.val.choose j),
    Nat.cast_sum]
  simp only [Nat.cast_mul]
  rw [interior_sum (Fact.out : p.Prime).pos _
    (by simp [Nat.choose_eq_zero_of_lt z.val_lt])
    (by simp [Nat.choose_eq_zero_of_lt y.val_lt]), kernel, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show p-(k+1) = p-1-k by omega, cast_choose _ _ (by omega),
    cast_choose _ _ (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, falling_succ]
  ring

end OrderedPhases.Defect
