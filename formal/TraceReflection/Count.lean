import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact evaluation of the nonic coefficient range in Theorem 1.
Expanding (1+2z)^G as ((1+z)+z)^G gives the diagonal below. For the
endpoint b=2q-1 only i=q contributes, with constant coefficient one
even though the corresponding exponent is -1. -/
open Finset

namespace TraceReflection

def coefficient (G b q : ℕ) : ℕ :=
  ∑ i ∈ range (q+1), G.choose i * (b-q-i).choose (q-i)

theorem last_coefficient (G b q : ℕ) (h : b + 1 = 2*q) :
    coefficient G b q = G.choose q := by
  rw [coefficient, sum_range_succ]
  have zero : (∑ i ∈ range q, G.choose i * (b-q-i).choose (q-i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [Nat.choose_eq_zero_of_lt (by omega : b-q-i < q-i), mul_zero]
  rw [zero, zero_add, Nat.sub_self, Nat.choose_zero_right, mul_one]

/-- A factorial evaluation avoids exponential recomputation of Pascal's
recursion. The numerical equalities below use kernel reduction. -/
private def bin (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

private def addTerms (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => addTerms f k + f k

private theorem terms_eq (f : ℕ → ℕ) (n : ℕ) :
    addTerms f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addTerms]
  | succ n ih => rw [addTerms, ih, sum_range_succ]

private def fast (G b q : ℕ) : ℕ :=
  addTerms (fun i => bin G i * bin (b-q-i) (q-i)) (q+1)

private theorem fast_eq (G b q : ℕ) : fast G b q = coefficient G b q := by
  simp only [fast, terms_eq, coefficient, bin, Nat.choose_eq_descFactorial_div_factorial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem nonic_prefix :
    (∑ q ∈ range 24, coefficient 28 45 q) = 15771484507250 := by
  have h : addTerms (fast 28 45) 24 = 15771484507250 := by decide +kernel
  simpa only [terms_eq, fast_eq] using h

theorem nonic_sizes :
    Nat.choose 40 5 = 658008 ∧ Nat.choose 28 5 = 98280 ∧ Nat.choose 28 4 = 20475 ∧
    Nat.choose 37 4 = 66045 ∧ 2 * (Nat.choose 40 5 - Nat.choose 36 5) = 562032 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem from_layers (H : ℕ → ℕ) (hpref : ∀ q < 24, H q = coefficient 28 45 q)
    (last : H 24 = 1) : (∑ q ∈ range 25, H q) = 15771484507251 := by
  have h : (∑ q ∈ range 24, H q) = 15771484507250 := by
    rw [← nonic_prefix]
    exact sum_congr rfl (fun q hq => hpref q (mem_range.mp hq))
  rw [sum_range_succ, h, last]

end TraceReflection
