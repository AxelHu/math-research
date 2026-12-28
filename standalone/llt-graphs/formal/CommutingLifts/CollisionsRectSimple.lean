module
public import CommutingLifts.CollisionsRectIdentify
public import CommutingLifts.CollisionsRectUnit

/-!
# Reading the ungraded rectangle product from the original LLT polynomial
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset MvPolynomial
open scoped Classical

namespace Rect
open Split Bridge Motion

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ} {n : ℕ}
    {i : T}

attribute [local instance high] regionEq


theorem reindex_plain {A B : Type*} [Fintype A] [Fintype B] {m : ℕ}
    (e : A ≃ B) (f : (A → Fin m) → ℤ) (k : (B → Fin m) → ℤ)
    (he : ∀ w, f (w ∘ e) = k w) : enumerate f = enumerate k := by
  unfold enumerate
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin m))) _ _ ?_
  intro w
  change monomial (expVec (freq w)) (k w) = monomial (expVec (freq (w ∘ e))) (f (w ∘ e))
  rw [Types.frequencies,he]

omit [Fintype C] [Fintype T] in
theorem singleton_value (A : Piece g i) (m : ℕ) :
    plain g (site i) m = poly A.height A.width m := by
  symm
  rw [enumerate_legal, plain]
  apply reindex_plain A.pos
  intro w
  rw [← translate A w]

def Rectangular (g : Grid V C T) := ∀ j, IsRectangle g j

end Rect

end Collisions

end
end CommutingLifts
