module
public import PriceChain.Rectangle

@[expose] public section

/-!
# The six readouts and the two observables

The sum and the skew readout enlarge the support code. Both test
pairs still land in disjoint sets of readouts, for any value of ξ.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X]

abbrev Quadruple (X : Type*) := Fin 4 → X

def six (ξ : K) : (Fin 4 ⊕ Bool) → Quadruple X →+ X
  | .inl i => AddMonoidHom.mk' (fun x => x i) (by intros; rfl)
  | .inr false => AddMonoidHom.mk' (fun x => ∑ i, x i)
      (by intros; simp [sum_add_distrib])
  | .inr true => AddMonoidHom.mk' (fun x => x 1 + ξ • x 2)
      (by intros; simp [smul_add]; abel)

def leftSlot : X →+ Quadruple X :=
  AddMonoidHom.mk' (fun x => ![x,0,0,-x]) (by
    intro x y
    funext i
    fin_cases i <;> simp [add_comm])

def rightSlot (j : Bool) : X →+ Quadruple X :=
  AddMonoidHom.mk' (fun x => if j then ![0,0,x,0] else ![0,x,0,0]) (by
    intro x y
    funext i
    cases j <;> fin_cases i <;> simp)

lemma disjoint_slots (ξ : K) (j : Bool) (x y : X) (i : Fin 4 ⊕ Bool) :
    six ξ i (leftSlot x) = 0 ∨ six ξ i (rightSlot j y) = 0 := by
  rcases i with i|(_|_)
  · cases j <;> fin_cases i <;> simp [six,leftSlot,rightSlot]
  · left; simp [six,leftSlot,Fin.sum_univ_four]
  · left; simp [six,leftSlot]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def Captured (f : Quadruple X → UnitAddCircle) (c d : Bi (ZMod p) X) : Prop :=
  ∀ (j : Bool) x y z, rectangle f (leftSlot x) (rightSlot j y) z =
    ZMod.toAddCircle ((if j then d else c) x y)

lemma capture {ξ : K} {f : Quadruple X → UnitAddCircle}
    (hf : Joint (six ξ) f) :
    ∃ c d : Bi (ZMod p) X, Captured p f c d := by
  let _ := Module.compHom X (algebraMap (ZMod p) K)
  obtain ⟨c,hc⟩ := hf.pair p leftSlot (rightSlot false) (disjoint_slots ξ false)
  obtain ⟨d,hd⟩ := hf.pair p leftSlot (rightSlot true) (disjoint_slots ξ true)
  refine ⟨c,d,?_⟩
  intro j
  cases j
  · exact hc
  · exact hd

def chainPhase (A : Series K E) (w : Quadruple E) : UnitAddCircle :=
  ZMod.toAddCircle (Algebra.trace (ZMod p) K (A 0 (w 0) (w 1) + A 1 (w 0) (w 2)))

lemma rectangle_chain (A : Series K E) (j : Bool) (x y : E) (z : Quadruple E) :
    rectangle (chainPhase p A) (leftSlot x) (rightSlot j y) z =
      ZMod.toAddCircle (Algebra.trace (ZMod p) K (A (if j then 1 else 0) x y)) := by
  cases j <;> simp [rectangle,chainPhase,leftSlot,rightSlot,map_add] <;> abel

def withAux (A : Series K E) (f : Quadruple X → UnitAddCircle)
    (w : Quadruple (E × X)) : UnitAddCircle :=
  chainPhase p A (fun i => (w i).1) + f (fun i => (w i).2)

omit [Module K X] in
lemma rectangle_aux (f : Quadruple X → UnitAddCircle) (A : Series K E)
    (j : Bool) (x y : E × X) (z : Quadruple (E × X)) :
    rectangle (withAux p A f) (leftSlot x) (rightSlot j y) z =
      ZMod.toAddCircle (Algebra.trace (ZMod p) K (A (if j then 1 else 0) x.1 y.1)) +
        rectangle f (leftSlot x.2) (rightSlot j y.2) (fun i => (z i).2) := by
  let u : Quadruple E := fun i => (z i).1
  have ha : (fun i => (leftSlot x i).1) = leftSlot x.1 := by
    funext i; fin_cases i <;> rfl
  have hb : (fun i => (leftSlot x i).2) = leftSlot x.2 := by
    funext i; fin_cases i <;> rfl
  have hc : (fun i => (rightSlot j y i).1) = rightSlot j y.1 := by
    funext i; cases j <;> fin_cases i <;> rfl
  have hd : (fun i => (rightSlot j y i).2) = rightSlot j y.2 := by
    funext i; cases j <;> fin_cases i <;> rfl
  rw [← rectangle_chain p A j x.1 y.1 u,
    ← ha,← hb,← hc,← hd]
  have rearrange (a b c d e f g h : UnitAddCircle) :
      a+b-(c+d)-(e+f)+(g+h) = (a-c-e+g) + (b-d-f+h) := by abel
  exact rearrange _ _ _ _ _ _ _ _

omit [Module K X] in
lemma Captured.test {f : Quadruple X → UnitAddCircle} {c d : Bi (ZMod p) X}
    (hf : Captured p f c d) (A : Series K E) (j : Bool) (x y : E × X)
    (z : Quadruple (E × X)) :
    rectangle (withAux p A f) (leftSlot x) (rightSlot j y) z =
      ZMod.toAddCircle (observed (A (if j then 1 else 0)) (if j then d else c) x y) := by
  rw [rectangle_aux, hf, observed, map_add]

end
end PhasePrices.Chain
