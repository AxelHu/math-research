import MarkedSecants.Finite
import MarkedSecants.Orderings

/-! Combine the single-sheet and pair contributions with the bound
from the ramification divisor, retaining all integer factors. -/
namespace MarkedSecants

variable {P : Type*} [AddCommGroup P]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem slope_forced {N j : ℕ} {b m R : ℤ} (hn : 2 ≤ N) (hj : 2 ≤ j)
    (test : m*((N : ℤ)-1) ≤ b*R*((j : ℤ)-1))
    (hsec : 0 ≤ (j : ℤ) * ((N-1).factorial : ℤ) * m -
      2*b*(j.choose 2 : ℤ)*R*((N-2).factorial : ℤ)) :
    m*((N : ℤ)-1) = b*R*((j : ℤ)-1) := by
  have hfac : ((N-1).factorial : ℤ) = ((N : ℤ)-1) * ((N-2).factorial : ℤ) := by
    have eq : (N-1).factorial = (N-1)*(N-2).factorial := by
      rw [show N-1 = (N-2).succ by omega, Nat.factorial_succ]
    rw [eq, Nat.cast_mul, Nat.cast_sub (show 1 ≤ N by omega)]
    simp
  have heq : (j : ℤ) * ((N-1).factorial : ℤ) * m -
      2*b*(j.choose 2 : ℤ)*R*((N-2).factorial : ℤ) =
      j*((N-2).factorial : ℤ) * (m*(N-1) - b*R*(j-1)) := by
    rw [hfac, show 2*b*(j.choose 2 : ℤ) = b*((j.choose 2 : ℤ)*2) by ring, pair_count]
    ring
  rw [heq] at hsec
  have hpos : 0 < (j : ℤ)*((N-2).factorial : ℤ) :=
    mul_pos (by omega) (by exact_mod_cast Nat.factorial_pos (N-2))
  exact le_antisymm test (sub_nonneg.mp (nonneg_of_mul_nonneg_right hsec hpos))

theorem finite_ordered_pencils (L K : P) (e : Equiv.Perm ι) {i k l : ι} {j : ℕ}
    {a b R m : ℤ} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l)
    (hj : 2 ≤ j) (hb : 1 ≤ b) (ha : 0 ≤ a)
    (ram : R = 4*((Fintype.card ι : ℤ)-1) + 2*(a+1))
    (test : m*((Fintype.card ι : ℤ)-1) ≤ b*R*((j : ℤ)-1))
    (finite : ∀ (n : ℤ), 0 < n → ∀ B : P, Set.Finite {A : P | n • A = B}) :
    Set.Finite {A : P |
      (j : ℤ) • (((orderings e {i,k}).card : ℤ) • (m • A - L)) -
        (b*(j.choose 2 : ℤ)) • ((2*((orderings e {i,k,l}).card : ℤ)) •
          ((R-4) • A - (2 : ℤ) • K)) = 0} := by
  have hn : 3 ≤ Fintype.card ι := by
    have le := Finset.card_le_univ ({i,k,l} : Finset ι)
    simpa [hik, hil, hkl] using le
  simp only [one_other e hik, prescribed_pair e hik hil hkl]
  exact finite_pencils L K hn hj hb ha ram test finite

end MarkedSecants
