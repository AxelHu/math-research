module

public import FourCircle
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Integrating symmetric multipliers

A normalized symmetric multiplier defines an abelian central extension.
Divisibility of the circle supplies a retraction onto the central circle. Its
value on the zero-phase section is the required phase function.
This argument includes groups with elements of even order.
-/

noncomputable section

namespace FourGame

abbrev Angle := UnitAddCircle

abbrev Pairing (X : Type*) [AddCommGroup X] := X →+ X →+ Angle

variable {X : Type*} [AddCommGroup X]

def Refines (B : Pairing X) (q : X → Angle) : Prop :=
  ∀ x y, q x + q y = q (x+y) + B x y

structure SymmetricForm (X : Type*) [AddCommGroup X] where
  form : Pairing X
  symm : ∀ x y, form x y = form y x

/-- Normalized symmetric cocycles need not be biadditive. -/
structure SymmetricCocycle (X : Type*) [AddCommGroup X] where
  form : X → X → Angle
  symm : ∀ x y, form x y = form y x
  zero : ∀ y, form 0 y = 0
  law : ∀ x y z, form x y + form (x+y) z = form y z + form x (y+z)

lemma SymmetricCocycle.right (S : SymmetricCocycle X) (x : X) : S.form x 0 = 0 :=
  (S.symm x 0).trans (S.zero x)

def SymmetricForm.toCocycle (S : SymmetricForm X) : SymmetricCocycle X where
  form x y := S.form x y
  symm := S.symm
  zero := by simp
  law := by
    intro x y z
    simp only [map_add, AddMonoidHom.add_apply]
    abel

@[ext] structure Extension (S : SymmetricCocycle X) where
  point : X
  phase : Angle

namespace Extension

variable {S : SymmetricCocycle X}

instance : Zero (Extension S) := ⟨⟨0,0⟩⟩

instance : Add (Extension S) :=
  ⟨fun u v => ⟨u.point + v.point, u.phase + v.phase + S.form u.point v.point⟩⟩

instance : Neg (Extension S) :=
  ⟨fun u => ⟨-u.point, -u.phase - S.form (-u.point) u.point⟩⟩

theorem point_add (u v : Extension S) : (u+v).point = u.point + v.point := rfl

theorem phase_add (u v : Extension S) :
    (u+v).phase = u.phase + v.phase + S.form u.point v.point := rfl

instance : AddCommGroup (Extension S) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w := by
    apply Extension.ext
    · simp only [point_add, add_assoc]
    simp only [phase_add, point_add]
    rw [add_assoc (u.phase + v.phase) (S.form _ _) w.phase,
      add_comm (S.form _ _) w.phase, ← add_assoc, add_assoc _ (S.form _ _), S.law]
    abel
  zero_add u := by
    apply Extension.ext
    · exact zero_add _
    change 0 + u.phase + S.form 0 u.point = _
    simp [S.zero]
  add_zero u := by
    apply Extension.ext
    · exact add_zero _
    change u.phase + 0 + S.form u.point 0 = _
    simp [S.right]
  neg_add_cancel u := by
    apply Extension.ext
    · exact neg_add_cancel _
    change -u.phase - S.form (-u.point) u.point + u.phase + S.form (-u.point) u.point = 0
    abel
  add_comm u v := by
    apply Extension.ext
    · exact add_comm _ _
    rw [phase_add, phase_add, S.symm u.point, add_comm u.phase]

def axis (S : SymmetricCocycle X) : Angle →+ Extension S where
  toFun a := ⟨0,a⟩
  map_zero' := rfl
  map_add' a b := by
    apply Extension.ext
    · exact (zero_add _).symm
    change a+b = a+b+S.form 0 0
    simp [S.zero]

theorem axis_injective (S : SymmetricCocycle X) : Function.Injective (axis S) :=
  fun _ _ h => congrArg Extension.phase h

def lift (S : SymmetricCocycle X) (x : X) : Extension S := ⟨x,0⟩

theorem lift_add (S : SymmetricCocycle X) (x y : X) :
    lift S x + lift S y = lift S (x+y) + axis S (S.form x y) := by
  apply Extension.ext
  · exact (add_zero _).symm
  change 0+0+S.form x y = 0+S.form x y+S.form (x+y) 0
  simp [S.right]

end Extension

open Extension

theorem integrate (S : SymmetricCocycle X) :
    ∃ q : X → Angle, ∀ x y, q x + q y = q (x+y) + S.form x y := by
  obtain ⟨r,hr⟩ := (Module.Baer.of_isDivisibleBy Angle).extension_property
    (axis S).toIntLinearMap (axis_injective S) (LinearMap.id : Angle →ₗ[ℤ] Angle)
  have hax (a : Angle) : r (axis S a) = a := LinearMap.congr_fun hr a
  refine ⟨fun x => r (lift S x), fun x y => ?_⟩
  rw [← map_add, lift_add, map_add, hax]

theorem exists_refinement (B : Pairing X) (hs : ∀ x y, B x y = B y x) :
    ∃ q : X → Angle, Refines B q :=
  integrate (SymmetricForm.toCocycle ⟨B,hs⟩)

theorem exists_half (a : Angle) : ∃ b : Angle, b+b = a := by
  obtain ⟨b,hb⟩ := IsDivisibleBy.exists_div a (by decide : (2 : ℕ) ≠ 0)
  exact ⟨b, (two_nsmul b).symm.trans hb⟩

end FourGame
