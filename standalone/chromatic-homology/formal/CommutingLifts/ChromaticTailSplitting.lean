module
public import CommutingLifts.ChromaticTailReassemble

/-!
# The primitive weight splitting for all target modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

variable {R B A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]
variable {P : Slots B R} {V : Conditions P M}

namespace Current

variable (F G : Current V A)

def plus : Current V A where
  val := F.val + G.val
  mem a b := V.allowed.add_mem (F.mem _ _) (G.mem _ _)
  skew i a b := by
    simp only [LinearMap.add_apply, Pi.add_apply, F.skew, G.skew]
    abel
  jac := by
    intro i j k h a b c
    simp only [LinearMap.add_apply, Pi.add_apply]
    rw [add_add_add_comm (F.val (a*b) c i), add_add_add_comm,
      F.jac h, G.jac h, add_zero]

def minus : Current V A where
  val := F.val - G.val
  mem a b := V.allowed.sub_mem (F.mem _ _) (G.mem _ _)
  skew i a b := by
    simp only [LinearMap.sub_apply, Pi.sub_apply, F.skew, G.skew]
    abel
  jac := by
    intro i j k h a b c
    simp only [LinearMap.sub_apply, Pi.sub_apply]
    rw [sub_add_sub_comm, sub_add_sub_comm, F.jac h, G.jac h, sub_zero]

lemma plus_variation (a b : A) (i : B) :
    (F.plus G).variation a b i = F.variation a b i + G.variation a b i := by
  simp only [variation_apply, plus, LinearMap.add_apply, Pi.add_apply]
  abel

def residual : Current V A := F.minus F.forms.lift

lemma residual_value (a b : A) (i : B) :
    F.residual.val a b i = F.residual.val (a*b) 1 i := by
  apply sub_eq_zero.mp
  change (F.val a b i - F.forms.lift.val a b i) -
    (F.val (a*b) 1 i - F.forms.lift.val (a*b) 1 i) = 0
  rw [sub_sub_sub_comm, ← variation_apply, ← variation_apply, Forms.lift_forms]
  exact sub_self _

def plain : Plain V A where
  val := F.residual.val.flip 1
  mem a := F.residual.mem a 1
  skew i a := by
    change F.residual.val a 1 (P.rev i) = -F.residual.val a 1 i
    rw [F.residual.skew, F.residual_value 1 a, one_mul]
  jac := by
    intro i j k h a
    have he := F.residual.jac h a 1 1
    rw [mul_one, one_mul, one_mul, F.residual_value 1 a, one_mul] at he
    exact he

lemma recover (a b : A) (i : B) :
    F.plain.val (a*b) i + F.forms.lift.val a b i = F.val a b i := by
  change F.residual.val (a*b) 1 i + _ = _
  rw [← F.residual_value]
  exact sub_add_cancel _ _

end Current

def combine (p : Plain V A × Forms V A) : Current V A :=
  p.1.lift.plus p.2.lift

lemma combine_forms (G : Plain V A) (D : Forms V A) :
    (combine (G,D)).forms = D := by
  apply Forms.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  funext i
  change (G.lift.plus D.lift).variation a b i = _
  rw [Current.plus_variation, Plain.lift_forms, Forms.lift_forms, zero_add]

lemma combine_plain (G : Plain V A) (D : Forms V A) :
    (combine (G,D)).plain = G := by
  apply Plain.ext
  apply LinearMap.ext
  intro a
  funext i
  have h := (combine (G,D)).recover a 1 i
  rw [mul_one, combine_forms] at h
  apply add_right_cancel (b := D.lift.val a 1 i)
  rw [h]
  change G.val (a*1) i + D.lift.val a 1 i = _
  rw [mul_one]

/-- A bijective decomposition, tested by arbitrary R-module targets M.
No flatness, rank restriction or division by 2 is used. -/
def splitJacobi (V : Conditions P M) (A : Type*) [CommRing A] [Algebra R A] :
    Current V A ≃ Plain V A × Forms V A where
  toFun F := (F.plain,F.forms)
  invFun := combine
  left_inv F := by
    apply Current.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    funext i
    exact F.recover a b i
  right_inv := by
    rintro ⟨G,D⟩
    exact Prod.ext (combine_plain G D) (combine_forms G D)

end ChromaticTail

end
end CommutingLifts
