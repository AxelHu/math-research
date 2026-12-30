module

public import FourClasses.Tensor

@[expose] public section

/-! # The obstruction group as the dual of the antisymmetrization kernel -/

noncomputable section
namespace FourClasses

open FourGame

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Extend the induced character on the image to the target. -/
theorem extends_iff (f : G →+ H) (p : G →+ Angle) :
    (∃ q : H →+ Angle, ∀ x, p x = q (f x)) ↔ ∀ x, f x = 0 → p x = 0 := by
  constructor
  · rintro ⟨q,hq⟩ x hx
    rw [hq,hx,map_zero]
  · intro h
    choose r hr using (fun y : f.range => (show ∃ x, f x = y.val from y.property))
    have eq (x y) (he : f x = f y) : p x = p y := by
      have hh := h (x-y) (by rw [map_sub,he,sub_self])
      rwa [map_sub,sub_eq_zero] at hh
    let χ : f.range →+ Angle := AddMonoidHom.mk' (fun z => p (r z)) (by
      intro x y
      rw [← map_add]
      exact eq _ _ (by rw [hr,map_add,hr,hr];rfl))
    obtain ⟨q,hq⟩ := Cyclic.extend _ χ
    exact ⟨q,fun x => (eq x (r (f.rangeRestrict x)) (hr (f.rangeRestrict x)).symm).trans
      (hq (f.rangeRestrict x)).symm⟩

def admissibleGroup (D : Diagonal G) : AddSubgroup (Pairing G) where
  carrier := {A | Admissible D A}
  zero_mem' := (Kernel.zero D).admissible
  add_mem' := fun ha hb => Admissible.add ha hb
  neg_mem' := fun ha => by simpa using (Kernel.zero D).admissible.sub ha

namespace Square

def antisym (D : Diagonal G) : Space D true →+ Space D false :=
  descend (B := pure D false - (pure D false).flip) {
    balanced := by
      intro x y
      change pure D false (D.M x) y - pure D false y (D.M x) =
        pure D false x (D.M y) - pure D false (D.M y) x
      rw [move,move]
    diagonal := by
      intro _ n x
      exact sub_eq_zero.mpr (move_power D false n x x)
  }

theorem antisym_pure (D : Diagonal G) (x y : G) :
    antisym D (pure D true x y) = pure D false x y - pure D false y x :=
  descend_pure _ _ _

def fromChar {D : Diagonal G} {w : Bool} (p : Space D w →+ Angle) : Pairing G :=
  AddMonoidHom.mk' (fun x => p.comp (pure D w x)) (by
    intro x y
    ext z
    simp only [AddMonoidHom.comp_apply,map_add,AddMonoidHom.add_apply])

theorem fromChar_apply {D : Diagonal G} {w : Bool} (p : Space D w →+ Angle) (x y : G) :
    fromChar p x y = p (pure D w x y) := rfl

theorem fromChar_balanced {D : Diagonal G} {w : Bool} (p : Space D w →+ Angle) :
    Balanced D (fromChar p) := fun x y => congrArg p (move D w x y)

theorem fromChar_admissible {D : Diagonal G} (p : Space D true →+ Angle) :
    Admissible D (fromChar p) := by
  constructor
  · intro x
    exact (congrArg p (diagonal D 0 x)).trans (map_zero p)
  · intro x
    exact (congrArg p (diagonal D 1 x)).trans (map_zero p)

variable {D : Diagonal G}

def toChar (A : admissibleGroup D) : Space D true →+ Angle :=
  descend (B := A.val) ⟨Admissible.balanced A.property, fun _ => Admissible.power A.property⟩

theorem toChar_apply (A : admissibleGroup D) (x y : G) :
    toChar A (pure D true x y) = A.val x y := descend_pure _ _ _

def obstruction (D : Diagonal G) :
    admissibleGroup D →+ ((antisym D).ker →+ Angle) :=
  AddMonoidHom.mk' (fun A => (toChar A).comp (antisym D).ker.subtype) (by
    intro A B
    have he : toChar (A+B) = toChar A + toChar B := by
      apply generated
      intro x y
      rw [toChar_apply,AddMonoidHom.add_apply,toChar_apply,toChar_apply]
      rfl
    rw [he]
    rfl)

theorem obstruction_surjective (D : Diagonal G) : Function.Surjective (obstruction D) := by
  intro χ
  obtain ⟨q,hq⟩ := Cyclic.extend _ χ
  let A : admissibleGroup D := ⟨fromChar q,fromChar_admissible q⟩
  have he : toChar A = q := generated (fun x y => toChar_apply A x y)
  refine ⟨A,?_⟩
  change (toChar A).comp (antisym D).ker.subtype = χ
  rw [he]
  exact AddMonoidHom.ext hq

theorem obstruction_zero_iff (A : admissibleGroup D) :
    obstruction D A = 0 ↔ Kernel D A.val := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := (extends_iff (antisym D) (toChar A)).mpr (by
      intro x hx
      exact DFunLike.congr_fun h (⟨x,hx⟩ : (antisym D).ker))
    refine ⟨fromChar q,fun x y => ?_,fromChar_balanced q⟩
    rw [alt,fromChar_apply,fromChar_apply,← map_sub,← antisym_pure,← hq,toChar_apply]
  · rintro ⟨P,hp,hb⟩
    have hv : Valid D false P := ⟨hb,by simp⟩
    have he : toChar A = (descend hv).comp (antisym D) := by
      apply generated
      intro x y
      rw [toChar_apply,AddMonoidHom.comp_apply,antisym_pure,map_sub,
        descend_pure,descend_pure]
      exact (hp x y).symm
    apply AddMonoidHom.ext
    intro x
    change toChar A x.val = 0
    rw [he,AddMonoidHom.comp_apply,show antisym D x.val = 0 from x.property,map_zero]

/-- Quotient by precisely the alternating parts of balanced pairings. -/
def duality (D : Diagonal G) :
    (admissibleGroup D ⧸ (obstruction D).ker) ≃+ ((antisym D).ker →+ Angle) :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ (obstruction_surjective D)

theorem class_equal_iff [Finite G] {s t : G × G → Angle} {A B : admissibleGroup D}
    (hs : Represents D A.val s) (ht : Represents D B.val t) :
    obstruction D A = obstruction D B ↔ Local D (s - t) := by
  rw [← sub_eq_zero,← map_sub,obstruction_zero_iff,hs.equivalent_iff ht]
  rfl

end Square
end FourClasses
end
