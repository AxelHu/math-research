module
public import CommutingLifts.MatroidTestsRookSpace

/-!
# The degree-zero separated space of a rook tuple is the full permutation space
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Restrictions Stock Equiv MvPolynomial
namespace Rooks

variable {s n : ℕ} {V : Type} {K : Type*} [Fintype V] [Field K]
    (R : Rooks s V) (o : OrderCode s)

variable (ot : Function.Surjective R.tag)

theorem unit (π : Part (Fintype.card (Fin (s+1)))) (K : Type*) [Field K] :
    Bridge.product (R.label o ot).fresh K π (R.label o ot).fresh.b = 1 :=
  prod_eq_one fun _ _ => pow_zero _

/-- Without collisions inside a component every separated word value is
independent. This is a statement on the actual image at degree zero. -/
theorem full_origin (v : Std V → K) : v ∈ (R.label o ot).origin K := by
  let A := R.label o ot
  let f : Std A.V → MvPolynomial A.V K := fun w => C (v w)
  have hf : (standard A.V).Spl (A.grid.graph (Setoid.comap A.fresh.c ⊥)) f := by
    rintro i j ⟨h,h'⟩
    have he : A.fresh.c (A.grid.tag i) = A.fresh.c (A.grid.tag j) := h'
    exact False.elim (R.no_internal o h (o.injective (separate_inj A.base he)))
  have hv : (C ∘ (v : Std A.V → K) : Std A.V → MvPolynomial A.T K) ∈ A.ambient K ⊥ := by
    rw [ambient, Bridge.space_bot, Grid.Setting.image_iff _ _ _ A.onto]
    refine ⟨f,hf,?_⟩
    funext w
    exact (R.project o f w).trans (rename_C _ _)
  have hh (w : Std A.V) :
      (C (v w) : MvPolynomial A.T K).IsHomogeneous 0 := isHomogeneous_C _ _
  have ht := Bridge.evaluate A.fresh _ (separate_inj A.base) ⊥ (A.sample K) hv hh
  have he : eval (A.sample K) ∘ (C ∘ (v : Std A.V → K)) = v := funext fun _ => eval_C _
  exact (he ▸ ht : (v : Std A.V → K) ∈ A.origin K)

end Rooks

end MatroidTests

end
end CommutingLifts
