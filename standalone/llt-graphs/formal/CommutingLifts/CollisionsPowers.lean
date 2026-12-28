module
public import CommutingLifts.CollisionsDifference

/-!
# Recognition of monomial multiplicities from their cumulative profiles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Polynomial Finset MvPolynomial
open scoped Classical
namespace Cumulative

variable {m d : ℕ} {F G : MvPolynomial (Fin m) ℤ[X]}


/-- A nonnegative increasing integral cumulative profile with total at
most one is a step function. No positivity assertion about the input
polynomial is assumed. -/
theorem pure_test (p : ℤ[X]) (hp : ∀ n, 0 ≤ through n p)
    (hm : Monotone fun n => through n p) (h1 : p.eval 1 ≤ 1) :
    p = 0 ∨ ∃ k : ℕ, p = Polynomial.X ^ k := by
  by_cases h : ∃ n, 0 < through n p
  · right
    let k := Nat.find h
    refine ⟨k,through_ext fun n => ?_⟩
    rw [through_pow]
    have hu : through n p ≤ 1 :=
      (hm (le_max_left n p.natDegree)).trans
        ((through_stable p (le_max_right n p.natDegree)).trans_le h1)
    split
    · rename_i hk
      exact le_antisymm hu (le_trans (Int.add_one_le_of_lt (Nat.find_spec h)) (hm hk))
    · rename_i hk
      exact le_antisymm (not_lt.mp (mt (Nat.find_min' h) hk)) (hp n)
  · left
    apply through_ext
    intro n
    rw [map_zero]
    exact le_antisymm (not_lt.mp (fun he => h ⟨n,he⟩)) (hp n)

def Powers (p q : ℤ[X]) :=
  ∀ i j : ℕ, p = Polynomial.X ^ i → q = Polynomial.X ^ j → j ≤ i

theorem from_powers {p q : ℤ[X]} (he : p.eval 1 = q.eval 1)
    (hp : p = 0 ∨ ∃ k : ℕ, p = Polynomial.X ^ k)
    (hq : q = 0 ∨ ∃ k : ℕ, q = Polynomial.X ^ k)
    (h : Powers p q) (n : ℕ) : 0 < through n p → 0 < through n q := by
  rcases hp with rfl|⟨i,rfl⟩
  · simp
  rcases hq with rfl|⟨j,rfl⟩
  · simp at he
  rw [through_pow,through_pow]
  split
  · rename_i hi
    rw [ite_eq_left ((h i j rfl rfl).trans hi)]
    exact id
  · simp

end Cumulative

end Collisions

end
end CommutingLifts
