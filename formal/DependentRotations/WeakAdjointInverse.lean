import DependentRotations.WeakRegular

/-!
# A bounded inverse on the image of the adjoint map
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}

variable [FiniteDimensional ℝ E]

theorem Plane.image_inverse (h : Plane T) (ha : A ∈ T) :
    ∃ L : Op →L[ℝ] Op, (∀ X, L X ∈ image T A) ∧
      ∀ X ∈ image T A, adj A (L X) = X := by
  let S := image T A
  let j : S →ₗ[ℝ] S := ((adj A).domRestrict S).codRestrict S
    (fun x => in_image A (h.image_le ha x.property))
  have hi : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    apply h.image_zero ha x.property
    exact congrArg Subtype.val hx
  let e := LinearEquiv.ofInjectiveEndo j hi
  obtain ⟨g,hg⟩ := e.symm.toLinearMap.exists_extend
  let L := (S.subtype.comp g).toContinuousLinearMap
  refine ⟨L,fun X => (g X).property,?_⟩
  intro X hx
  let x : S := ⟨X,hx⟩
  have hval : g X = e.symm x := DFunLike.congr_fun hg x
  change (e (g X)).val = X
  rw [hval,e.apply_symm_apply]

structure Splitting (T : Submodule ℝ Op) (A : Op) (P : Op →L[ℝ] Op) : Prop where
  mem : ∀ {X}, X ∈ T → P X ∈ T
  central : ∀ {X}, X ∈ T → adj A (P X) = 0
  residue : ∀ {X}, X ∈ T → X - P X ∈ image T A

theorem Plane.split (h : Plane T) (ha : A ∈ T) : ∃ P, Splitting T A P := by
  obtain ⟨L,hL,hi⟩ := h.image_inverse ha
  let P := ContinuousLinearMap.id ℝ Op - L.comp (adj A).toContinuousLinearMap
  have he (X : Op) : P X = X - L (adj A X) := rfl
  refine ⟨P,?_,?_,?_⟩
  · intro X hx
    rw [he]
    exact T.sub_mem hx (h.image_le ha (hL _))
  · intro X hx
    rw [he,map_sub,hi _ (in_image A hx),sub_self]
  · intro X _
    rw [he,sub_sub_cancel]
    exact hL _

end DependentRotations.Mixing.Single
