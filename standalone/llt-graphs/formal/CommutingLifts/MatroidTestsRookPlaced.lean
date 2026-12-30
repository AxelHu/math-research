module
public import CommutingLifts.MatroidTestsRookOrigin

/-!
# A single labelled regular representation for all rook-strip shapes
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

/-- The regular representation written without an order on the boxes.
The order in each skew chart can then be set by that chart. -/
def regular (V K : Type*) [Field K] : Perm V →* Module.End K (Std V → K) where
  toFun σ := LinearMap.pi fun w => LinearMap.proj (left σ⁻¹ w)
  map_one' := by
    apply LinearMap.ext
    intro v
    funext w
    change v (left (1 : Perm V)⁻¹ w) = v w
    simp [left]
  map_mul' σ τ := by
    apply LinearMap.ext
    intro v
    funext w
    change v (left (σ * τ)⁻¹ w) = v (left τ⁻¹ (left σ⁻¹ w))
    simp [left,mul_assoc]

variable (ot : Function.Surjective R.tag)

theorem acts (σ : Perm V) (v : Std V → K) :
    representation (R.skew o).Cell K σ v = regular V K σ v := by
  funext w
  obtain ⟨τ,rfl⟩ := (std V).surjective w
  change representation (R.skew o).Cell K σ v (std _ τ) = v (left σ⁻¹ (std V τ))
  exact (Regular.translate (V := (R.skew o).Cell) σ τ v).trans (by rw [Stock.left_std]; rfl)

def placement (K : Type*) [Field K] : (R.label o ot).Placement (regular V K) where
  e := Equiv.refl _
  iso :=
    { fwd := (LinearMap.id : (Std V → K) →ₗ[K] _).codRestrict _ fun v => R.full_origin o ot v
      inv := ((R.label o ot).origin K).subtype
      ht := fun σ v => Subtype.ext (R.acts o σ v).symm
      hi := fun σ v => R.acts o σ v.val
      left := fun _ => rfl
      right := fun _ => rfl }

end Rooks

end MatroidTests

end
end CommutingLifts
