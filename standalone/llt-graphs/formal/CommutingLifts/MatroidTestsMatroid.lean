module
public import CommutingLifts.MatroidTestsQuotient
public import CommutingLifts.MatroidTestsInversions

/-!
# The Tutte specialization stated directly with a mathlib matroid
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Grid Restrictions Polynomial Alternant

variable {s d : ℕ} {V C T : Type*}
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder V] [LinearOrder C] [LinearOrder T]
    {g : Grid V C T} (D : g.Setting s)

namespace OnPairs

variable (A : OnPairs s d)

/-- The matroid test depends on the selected copies only through their
full count and the closure of their unordered support. -/
def tutte {E : Type*} [Fintype E] (x y : E → Clr s) : ℤ[X] :=
  ∑ J : Finset E with A.M.closure (support x y J) = A.M.E, (X-1)^(J.card-d)

def weight {L : Type*} [LinearOrder L] (u : V → L) : ℤ[X] :=
  if g.Valid u then A.tutte (Flats.left D u) (Flats.right D u) else 0

def psi (n : ℕ) := enumerate (A.weight D (L := Fin n))

end OnPairs

namespace Graphic

variable (A : Graphic s d)

theorem tutte_eq {E : Type*} [Fintype E] (x y : E → Clr s) :
    A.toOnPairs.tutte x y = A.family.spanning x y := by
  rw [OnPairs.tutte, Flats.spanning]
  refine sum_congr ?_ fun _ _ => rfl
  ext J
  exact by rw [mem_filter,mem_filter,A.criterion]

theorem weight_eq {L : Type*} [LinearOrder L] (u : V → L) :
    A.toOnPairs.weight D u = A.family.weight D u := by
  rw [OnPairs.weight,Flats.weight,A.tutte_eq]

theorem psi_eq (n : ℕ) : A.toOnPairs.psi D n = A.family.test D n :=
  congrArg enumerate (funext fun u => A.weight_eq D u)

end Graphic

end MatroidTests

end
end CommutingLifts
