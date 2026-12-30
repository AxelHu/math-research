module
public import PriceParity.Shear
public import PriceParity.Detection
public import PriceParity.Affine

@[expose] public section

/-!
# Realizing an admissible match on two copies

The witness is given by actual alphabet maps, not by a formal
congruence in a quiver. The proof uses the scalar second-difference
test only at the last step, to pass from equality of polarizations
to an affine phase identity.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def Admissible (L : J → I → K) (f : Phase I X) (g : Phase I Z) (b : Phase I Y) : Prop :=
  ∃ (P : X ≃ₗ[K] Z) (t : I → Z) (A : End K X)
    (C : X →ₗ[K] Y) (D : Y →ₗ[K] X) (F R : End K X),
    Bilateral L f (affine g P.toLinearMap t) A ∧ Represents L f b A C D F R

variable {f : Phase I X} {g : Phase I Z} {b : Phase I Y} {g' : Phase I X}
    {A F R : End K X} {C : X →ₗ[K] Y} {D : Y →ₗ[K] X}

lemma pull_doubled (L : J → I → K) (g : Phase I Z) (b : Phase I Y)
    (P : X ≃ₗ[K] Z) (t : I → Z) :
    AffineEq L (doubled (affine g P.toLinearMap t) b) (doubled g b) := by
  have h : AffineEq L (affine g P.toLinearMap t) g := ⟨P,t,rfl⟩
  exact (h.join h).join (.refl L b)

variable [CharP K 2] [Finite X] [Finite Y] [FiniteDimensional K X] [FiniteDimensional K Y]

omit [Finite X] [Finite Y] in
theorem shear_identity (hd : ScalarDetection L) (ha : Bilateral L f g' A)
    (h : Represents L f b A C D F R) :
    cls L (doubled g' b) =
      cls L (affine (doubled f b) (shear A C D F) 0) := by
  apply hd.identify
  intro W _ _ x y
  rw [polar,polar,val_affine,val_affine,val_affine,
    show (fixed L 0 : Route L W (Triple X Y)) = 0 from rfl,
    add_zero,add_zero,add_zero,map_add]
  exact (shear_polar ha h x y).symm

theorem Admissible.double (hd : ScalarDetection L) (h : Admissible L f g b) :
    AffineEq L (doubled f b) (doubled g b) := by
  obtain ⟨P,t,M,C,D,F,R,ha,hr⟩ := h
  have hu : AffineEq L (doubled (affine g P.toLinearMap t) b) (doubled f b) :=
    ⟨shearEquiv M C D F ha.unit,0,shear_identity hd ha hr⟩
  exact hu.symm.trans (pull_doubled L g b P t)

end
end PhasePrices.Parity
