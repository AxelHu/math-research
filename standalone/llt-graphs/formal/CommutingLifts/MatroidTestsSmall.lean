module
public import CommutingLifts.MatroidTestsBinary

/-!
# The binary attacking pair as a translation operator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

namespace Rooks

variable {s : ℕ} {V : Type*} [Fintype V] (R : Rooks s V) (o : OrderCode s)

omit [Fintype V] in
theorem asymmetric {i j} (h : R.before o i j) : ¬ R.before o j i := by
  unfold before at *
  omega

omit [Fintype V] in
theorem irreflexive (i) : ¬ R.before o i i := fun h => R.asymmetric o h h

theorem expand [DecidableEq V] (f : Bag s → ℤ) (x y : ℤ) :
    R.test o f x y = ∑ w : V → Fin 2, word x y w * f (R.inversions o w) := by
  unfold test
  congr 2
  exact Subsingleton.elim _ _

theorem splitWords {n : ℕ} (f : (Fin (n+1) → Fin 2) → ℤ) :
    ∑ w, f w = ∑ i, ∑ w : Fin n → Fin 2, f (Fin.cons i w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)),
    Fintype.sum_prod_type]
  rfl

theorem pairs (R : Rooks s (Fin 2)) (h : R.level 0 = R.level 1)
    (hb : R.before o 0 1) (f : Bag s → ℤ) (x y : ℤ) :
    R.test o f x y =
      (x^2 + x*y + y^2)*f 0 + x*y*f (Bag.one s(R.tag 0,R.tag 1)) := by
  rw [expand, splitWords]
  simp only [splitWords (n := 0), Fintype.sum_unique,
    Fin.sum_univ_two, word, Fin.prod_univ_two, inversions]
  simp [h, hb, R.asymmetric o hb, R.irreflexive o]
  ring

end Rooks

end MatroidTests

end
end CommutingLifts
