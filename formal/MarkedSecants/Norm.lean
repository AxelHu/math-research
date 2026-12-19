import MarkedSecants.Coefficients
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The norm relation holds inside an arbitrary abelian group. In particular
the common integer multiplier is retained even when the group has torsion. -/
namespace MarkedSecants

variable {P : Type*} [AddCommGroup P]

def normCoefficient (N j b R m : ℤ) := b * (j-1) * (R-4) - m * (N-2)

theorem norm_identity (N j b a R m : ℤ) (ram : R = 4*(N-1) + 2*(a+1)) :
    (N-1) * normCoefficient N j b R m =
    2*b*(j-1)*(a+1) + (N-2) * (b*R*(j-1) - m*(N-1)) := by
  rw [normCoefficient, ram]
  ring

theorem norm_positive {N j b a R m : ℤ} (hn : 2 ≤ N) (hj : 2 ≤ j)
    (hb : 1 ≤ b) (ha : 0 ≤ a) (ram : R = 4*(N-1) + 2*(a+1))
    (test : m*(N-1) ≤ b*R*(j-1)) : 0 < normCoefficient N j b R m := by
  have pos : 0 < (N-1) * normCoefficient N j b R m := by
    rw [norm_identity N j b a R m ram]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by positivity) (by omega)) (by omega))
      (mul_nonneg (by omega) (sub_nonneg.mpr test))
  exact pos_of_mul_pos_right pos (by omega)

theorem norm_sum (L K A : P) (N j b R m f : ℤ) :
    j • (((N-2)*f) • (m • A - L)) -
      (b*(j*(j-1))) • (f • ((R-4) • A - (2 : ℤ) • K)) =
    -(j*f) • ((N-2) • L - (2*b*(j-1)) • K + normCoefficient N j b R m • A) := by
  unfold normCoefficient
  module

theorem pair_count (j : ℕ) : (j.choose 2 : ℤ) * 2 = j*((j : ℤ)-1) := by
  by_cases h : j = 0
  · simp [h]
  have eq := Nat.choose_succ_right_eq j 1
  rw [Nat.choose_one_right] at eq
  have he : ((j.choose 2 * 2 : ℕ) : ℤ) = ((j * (j-1) : ℕ) : ℤ) := by exact_mod_cast eq
  push_cast [Nat.cast_sub (show 1 ≤ j by omega)] at he
  exact he

theorem omitted_sheet (L K A : P) {N : ℕ} (hn : 3 ≤ N) (j : ℕ) (b R m : ℤ)
    (relation :
      (j : ℤ) • (((N-2).factorial : ℤ) • (m • A - L)) -
        (b*(j.choose 2 : ℤ)) • ((2*((N-3).factorial : ℤ)) •
          ((R-4) • A - (2 : ℤ) • K)) = 0) :
    ((j : ℤ)*((N-3).factorial : ℤ)) •
      (((N : ℤ)-2) • L - (2*b*((j : ℤ)-1)) • K +
        normCoefficient N j b R m • A) = 0 := by
  have fac : ((N-2).factorial : ℤ) = ((N : ℤ)-2)*((N-3).factorial : ℤ) := by
    have eq : (N-2).factorial = (N-2)*(N-3).factorial := by
      rw [show N-2 = (N-3).succ by omega, Nat.factorial_succ]
    rw [eq, Nat.cast_mul, Nat.cast_sub (show 2 ≤ N by omega)]
    norm_num
  have pairs : b*(j.choose 2 : ℤ) * 2 = b*((j : ℤ)*(j-1)) := by
    rw [mul_assoc, pair_count]
  rw [fac, mul_smul (2 : ℤ), ← mul_smul (b*(j.choose 2 : ℤ)) (2 : ℤ),
    pairs, norm_sum, neg_smul, neg_eq_zero] at relation
  exact relation

end MarkedSecants
