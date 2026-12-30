module
public import CommutingLifts.MatroidTestsSmall

/-!
# The binary attacking triple gives precisely the edge slide equation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Bag

/-- Change under moving an edge across the opposite edge of a triangle. -/
def slide {s : ℕ} (f : Bag s → ℤ) (e a b : Edge s) (m : Bag s) :=
  f (m + (one a + one e)) - f (m + one a) -
    (f (m + (one e + one b)) - f (m + one b))

namespace Rooks

variable {s : ℕ} (R : Rooks s (Fin 3)) (o : OrderCode s)

structure InOrder : Prop where
  l : R.level 1 = R.level 0
  r : R.level 2 = R.level 0
  ab : R.before o 0 1
  ac : R.before o 0 2
  bc : R.before o 1 2

theorem triple_inv (h : R.InOrder o) (w : Fin 3 → Fin 2) :
    R.inversions o w =
      ((if w 1 < w 0 then one s(R.tag 0,R.tag 1) else 0) +
       (if w 2 < w 0 then one s(R.tag 0,R.tag 2) else 0)) +
      (if w 2 < w 1 then one s(R.tag 1,R.tag 2) else 0) := by
  simp [inversions, Fin.sum_univ_three, R.irreflexive o, h.l, h.r, h.ab, h.ac, h.bc,
    R.asymmetric o h.ab, R.asymmetric o h.ac, R.asymmetric o h.bc]

theorem triple (h : R.InOrder o) (f : Bag s → ℤ) (m : Bag s) (x y : ℤ) :
    R.test o (fun n => f (m+n)) x y - R.test o (fun n => f (m+n)) y x =
      x*y*(x-y) * slide f s(R.tag 0,R.tag 2) s(R.tag 0,R.tag 1) s(R.tag 1,R.tag 2) m := by
  rw [expand, expand, splitWords, splitWords]
  simp only [splitWords (n := 1), splitWords (n := 0), Fintype.sum_unique,
    Fin.sum_univ_two, word, Fin.prod_univ_three, R.triple_inv o h]
  have last (a : Fin 2) (w : Fin 2 → Fin 2) :
      (Fin.cons a w : Fin 3 → Fin 2) 2 = w 1 := rfl
  simp [slide, last]
  ring

end Rooks

end MatroidTests

end
end CommutingLifts
