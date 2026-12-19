import MarkedSecants.Norm
import Mathlib.Data.Set.Finite.Basic

/-! Finiteness of exceptional pencils using finiteness of the nonzero
multiplication maps. No cancellation of a torsion class is made. -/
namespace MarkedSecants

variable {P : Type*} [AddCommGroup P]

theorem finite_solutions (Y : P) {k u : ℤ} (hk : 0 < k) (hu : 0 < u)
    (finite : ∀ (n : ℤ), 0 < n → ∀ B : P, Set.Finite {A : P | n • A = B}) :
    Set.Finite {A : P | k • (Y + u • A) = 0} := by
  refine (finite (k*u) (mul_pos hk hu) (-(k • Y))).subset ?_
  intro A h
  change k • (Y + u • A) = 0 at h
  change (k*u) • A = -(k • Y)
  rw [smul_add, add_comm, ← mul_smul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem finite_pencils (L K : P) {N j : ℕ} {a b R m : ℤ}
    (hn : 3 ≤ N) (hj : 2 ≤ j) (hb : 1 ≤ b) (ha : 0 ≤ a)
    (ram : R = 4*((N : ℤ)-1) + 2*(a+1))
    (test : m*((N : ℤ)-1) ≤ b*R*((j : ℤ)-1))
    (finite : ∀ (n : ℤ), 0 < n → ∀ B : P, Set.Finite {A : P | n • A = B}) :
    Set.Finite {A : P |
      (j : ℤ) • (((N-2).factorial : ℤ) • (m • A - L)) -
        (b*(j.choose 2 : ℤ)) • ((2*((N-3).factorial : ℤ)) •
          ((R-4) • A - (2 : ℤ) • K)) = 0} := by
  have pos := norm_positive (by omega) (by omega) hb ha ram test
  have mult : 0 < (j : ℤ)*((N-3).factorial : ℤ) :=
    mul_pos (by omega) (by exact_mod_cast Nat.factorial_pos (N-3))
  refine (finite_solutions (((N : ℤ)-2) • L - (2*b*((j : ℤ)-1)) • K) mult pos finite).subset ?_
  exact fun A h => omitted_sheet L K A hn j b R m h

end MarkedSecants
