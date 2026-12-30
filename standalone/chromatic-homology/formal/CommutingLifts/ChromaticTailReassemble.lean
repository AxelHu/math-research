module
public import CommutingLifts.ChromaticTailLeibniz

/-!
# Reassembling a weighted Jacobi cocycle without division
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

namespace Forms

variable (D : Forms V A)

lemma right_unit (a : A) (i : B) : D.val a 1 i = 0 := by
  have h := D.leibniz a 1 1 i
  rw [mul_one, mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma swap (a b : A) (i : B) :
    D.val 1 (a*b) i = D.val a b i + D.val b a i := by
  simpa only [one_mul] using D.leibniz 1 a b i

lemma cycle (a b c : A) (i : B) :
    D.val 1 (a*b*c) i = D.val (a*b) c i + D.val (b*c) a i + D.val (c*a) b i := by
  rw [swap, D.leibniz c a b i, mul_comm c b]
  abel

def liftMap : A →ₗ[R] A →ₗ[R] (B → M) :=
  D.val - (LinearMap.mul R A).compr₂
    ((LinearMap.id - weightMap P M).comp (D.val 1))

lemma liftMap_apply (a b : A) (i : B) :
    D.liftMap a b i = D.val a b i - (1-P.wt i) • D.val 1 (a*b) i := by
  rw [sub_smul, one_smul]
  rfl

lemma liftMap_skew (i : B) (a b : A) :
    D.liftMap a b (P.rev i) = -D.liftMap b a i := by
  rw [liftMap_apply, liftMap_apply, D.symm, D.symm, P.opposite, mul_comm b a, D.swap]
  module

lemma liftMap_jac {i j k : B} (h : P.tri i j k) (a b c : A) :
    D.liftMap (a*b) c i + D.liftMap (b*c) a j + D.liftMap (c*a) b k = 0 := by
  have hw : P.wt k = 2 - (P.wt i + P.wt j) := by
    rw [← P.total h]
    ring
  rw [liftMap_apply, liftMap_apply, liftMap_apply, ← D.invariant h, ← D.invariant h,
    D.invariant (P.rot (P.rot h)), D.invariant (P.rot (P.rot h)), hw,
    show b*c*a = a*b*c by ring, show c*a*b = a*b*c by ring, D.cycle]
  module

def lift : Current V A where
  val := D.liftMap
  mem a b := V.allowed.sub_mem (D.mem a b)
    (V.allowed.sub_mem (D.mem 1 (a*b)) (V.stable _ (D.mem _ _)))
  skew := D.liftMap_skew
  jac := D.liftMap_jac

lemma lift_forms (a b : A) (i : B) : D.lift.variation a b i = D.val a b i := by
  rw [Current.variation_apply]
  change D.liftMap _ _ _ - D.liftMap _ _ _ = _
  rw [liftMap_apply, liftMap_apply, mul_one, D.right_unit]
  abel

end Forms

namespace Plain

variable (G : Plain V A)

def lift : Current V A where
  val := (LinearMap.mul R A).compr₂ G.val
  mem a b := G.mem (a*b)
  skew i a b := by
    change G.val (a*b) (P.rev i) = -G.val (b*a) i
    rw [G.skew, mul_comm]
  jac := by
    intro i j k h a b c
    change G.val (a*b*c) i + G.val (b*c*a) j + G.val (c*a*b) k = 0
    rw [show b*c*a = a*b*c by ring, show c*a*b = a*b*c by ring]
    exact G.jac h _

lemma lift_forms (a b : A) (i : B) : G.lift.variation a b i = 0 := by
  change G.val (a*b) i - G.val (a*b*1) i = 0
  rw [mul_one, sub_self]

end Plain

end ChromaticTail

end
end CommutingLifts
