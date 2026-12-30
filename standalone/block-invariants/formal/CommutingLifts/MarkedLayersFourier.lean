module
public import CommutingLifts.MarkedLayersProfile
public import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# A double coset contributes exactly one line when the two generators match
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Fourier

open Module

variable (K : Type*) [Field K] {A : Type*} [CommGroup A]
variable (J : Subgroup A) (u : A)

/-- Eigenvectors in the translation space of the characters of J.
The coordinate indexed by η is the coefficient of the inverse character. -/
def fibre : Submodule K ((J →* Kˣ) → K) where
  carrier := {f | ∀ (χ : A →* Kˣ) (η : J →* Kˣ),
    f (χ.comp J.subtype * η) = χ u * f η}
  zero_mem' := by simp
  add_mem' ha hb := by
    intro χ η
    simp only [Pi.add_apply, ha χ η, hb χ η, mul_add]
  smul_mem' k a ha := by
    intro χ η
    simp only [Pi.smul_apply, smul_eq_mul, ha χ η, mul_left_comm k]

variable [Finite A] [HasEnoughRootsOfUnity K (Monoid.exponent A)]

/-- If the label is absent from J the fibre vanishes. -/
theorem outside (h : u ∉ J) : fibre K J u = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  ext η
  by_contra hne
  apply h
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff K J u).mp
  intro χ hχ
  have he : χ.comp J.subtype = 1 := by
    apply MonoidHom.ext
    intro z
    exact hχ z z.property
  have e := hf χ η
  erw [he, one_mul] at e
  apply Units.ext
  change (χ u : K) = 1
  exact mul_right_cancel₀ hne (e.symm.trans (one_mul (f η)).symm)

/-- At a match evaluation at the trivial character is a coordinate. -/
def line (h : u ∈ J) : fibre K J u ≃ₗ[K] K where
  toFun f := f.val 1
  invFun x :=
    ⟨fun η : J →* Kˣ => (η ⟨u,h⟩ : K) * x, by
      intro χ η
      simp [mul_assoc]⟩
  left_inv f := by
    ext η
    obtain ⟨χ, rfl⟩ := MonoidHom.domRestrict_surjective K J η
    have e := f.property χ 1
    erw [mul_one] at e
    exact e.symm
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem multiplicity :
    finrank K (fibre K J u) = if u ∈ J then 1 else 0 := by
  split
  · rename_i h
    rw [(line K J u h).finrank_eq, finrank_self]
  · rename_i h
    rw [outside K J u h, finrank_bot]

end Fourier

end MarkedLayers

end
end CommutingLifts
