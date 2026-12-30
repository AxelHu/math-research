module
public import CommutingLifts.UnitCutsSeparation
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# The initial quadratic remainder and the surviving bivariate coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Quadratic
variable {S : Type*} [CommRing S]

def quotientSlope (a b : S) (l : ℕ) :=
  ∑ j ∈ range l, b^(l-1-j) * a^j

theorem slope_next (a b : S) (l : ℕ) :
    quotientSlope a b (l+1) = a*quotientSlope a b l + b^l := by
  unfold quotientSlope
  rw [sum_range_succ', mul_sum]
  congr 1
  · refine sum_congr rfl ?_
    intro j hj
    rw [show l+1-1-(j+1) = l-1-j by omega, pow_succ]
    ring
  · simp

lemma factor (t a b : S) (h : (t-a)*(t-b) = 0) (l : ℕ) :
    t^l*(t-b) = a^l*(t-b) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : t * (t-b) = a * (t-b) := sub_eq_zero.mp (by rw [← sub_mul]; exact h)
    rw [pow_succ, mul_assoc, e, mul_left_comm, ih, pow_succ', mul_assoc]

theorem remainder (t a b : S) (h : (t-a)*(t-b) = 0) (l : ℕ) :
    t^l = b^l + (t-b)*quotientSlope a b l := by
  induction l with
  | zero => simp [quotientSlope]
  | succ l ih =>
    rw [pow_succ', ih, slope_next, mul_add, ← mul_assoc t (t-b)]
    have f := factor t a b h 1
    rw [pow_one, pow_one] at f
    rw [f, pow_succ]
    ring

open Polynomial

/-- All terms of total degree below l have vanished. -/
def Above (l : ℕ) (f : S[X][X]) : Prop :=
  ∀ i j, i+j < l → (f.coeff i).coeff j = 0

theorem survives_initial [Nontrivial S] {i n l : ℕ} (lo : 0 < i)
    (hi : i ≤ l) (sum : l+1 ≤ i+n) (f g w : S[X][X]) (hw : Above l w) :
    quotientSlope (X : S[X][X]) (C X) l ≠ X^i * f + C (X^n) * g + w := by
  intro e
  have t := congrArg (fun p : S[X][X] => (p.coeff (i-1)).coeff (l-i)) e
  unfold quotientSlope at t
  rw [finsetSum_coeff, sum_eq_single_of_mem (i-1) (mem_range.mpr (by omega))] at t
  · rw [← C_pow, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_X_pow,
        ite_eq_left (show l-i = l-1-(i-1) by omega)] at t
    simp only [coeff_add, coeff_X_pow_mul', coeff_C_mul, hw _ _ (show i-1+(l-i)<l by omega),
      ite_eq_right (show ¬i ≤ i-1 by omega), ite_eq_right (show ¬n ≤ l-i by omega),
      coeff_zero, add_zero] at t
    exact one_ne_zero t
  · intro j _ ne
    rw [← C_pow, coeff_C_mul_X_pow, ite_eq_right (Ne.symm ne)]

end Quadratic

end UnitCuts

end
end CommutingLifts
