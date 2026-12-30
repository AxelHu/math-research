module
public import PriceFrame.Projection

@[expose] public section

/-!
# Scalar coordinates over any finite field

Choose a character separating one from zero. Its scalar translates
give every additive character of the field exactly once. The induced
coordinates on a finite vector space take scalar precomposition of
a character to multiplication by that scalar. No prime-field or
trace-pairing hypothesis is needed.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer

variable {F : Type} [Field F] [Fintype F] {W : Type*} [AddCommGroup W]
    [Fintype W] [Module F W]

lemma exists_character (F : Type) [Field F] [Fintype F] : ∃ χ : Dual F, χ ≠ 1 := by
  by_contra! h
  apply one_ne_zero (α := F)
  exact AddChar.forall_apply_eq_zero.mp (fun χ => by rw [h χ]; rfl)

def scalarDual (F : Type) [Field F] [Fintype F] : F ≃+ Dual F := by
  let χ := (exists_character F).choose
  let f : F →+ Dual F := AddMonoidHom.mk' χ.mulShift
    (fun a b => (χ.mulShift_mul a b).symm)
  refine AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨(injective_iff_map_eq_zero f).mpr ?_,AddChar.card_eq.symm⟩)
  intro a ha
  by_contra hn
  exact (exists_character F).choose_spec ((χ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr hn)).mp ha)

lemma scalar_inverse (χ : Dual F) (c : F) :
    (scalarDual F).symm (χ.mulShift c) = (scalarDual F).symm χ * c := by
  apply (scalarDual F).injective
  rw [AddEquiv.apply_symm_apply]
  have h (x : F) : (scalarDual F) (x * c) = ((scalarDual F) x).mulShift c :=
    ((exists_character F).choose.mulShift_mulShift x c).symm
  rw [h, AddEquiv.apply_symm_apply]

def dilate (c : F) (ψ : Dual W) : Dual W :=
  ψ.compAddMonoidHom (AddMonoidHom.mk' (fun z => c • z) (smul_add c))

def dualCoordinates (F : Type) [Field F] [Fintype F] (W : Type*) [AddCommGroup W] [Fintype W]
    [Module F W] : Dual W ≃+ (Fin (finrank F W) → F) :=
  let x := (finBasis F W).equivFun.toAddEquiv
  let a := AddEquiv.ofBijective (AddMonoidHom.pi (modeHom x))
    (coordinates (A := fun _ => F) x).symm.bijective
  a.trans (AddEquiv.piCongrRight (fun _ => (scalarDual F).symm))

theorem dual_dilate (c : F) (ψ : Dual W) (i : Fin (finrank F W)) :
    dualCoordinates F W (dilate c ψ) i = dualCoordinates F W ψ i * c := by
  let x := (finBasis F W).equivFun
  have h : modes x.toAddEquiv (dilate c ψ) i = (modes x.toAddEquiv ψ i).mulShift c := by
    apply AddChar.ext
    intro z
    rw [modes_apply, AddChar.mulShift_apply, modes_apply]
    change ψ (c • x.symm (Pi.single i z)) = ψ (x.symm (Pi.single i (c • z)))
    rw [Pi.single_smul', map_smul x.symm]
  exact (congrArg (scalarDual F).symm h).trans (scalar_inverse _ _)

end
end PhasePrices.Frame
