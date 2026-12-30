module
public import PriceParity.Absorb
public import PriceParity.Repeat

@[expose] public section

/-!
# The commutative monoid of actual affine phase classes

Addition uses the product alphabet and the sum of the two phase
functions. Equality is exactly the affine phase identity modulo
readout functions, including arbitrary translations.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

structure Code (K : Type u) [Field K] (I : Type*) where
  space : Type u
  [group : AddCommGroup space]
  [modK : Module K space]
  [finite : Finite space]
  phase : Phase I space

attribute [instance] Code.group Code.modK Code.finite

instance Code.fd (c : Code K I) : FiniteDimensional K c.space := Module.Finite.of_finite

def Code.sum (a b : Code K I) : Code K I :=
  ⟨a.space × b.space,together a.phase b.phase⟩

def blank (K : Type u) [Field K] (I : Type*) : Code K I :=
  ⟨Fin 0 → K,0⟩

def phaseSetoid (L : J → I → K) : Setoid (Code K I) where
  r a b := AffineEq L a.phase b.phase
  iseqv := ⟨fun a => .refl L a.phase,fun h => AffineEq.symm h,fun h g => AffineEq.trans h g⟩

def States (L : J → I → K) := Quotient (phaseSetoid L)

def code (L : J → I → K) (a : Code K I) : States L := Quotient.mk _ a

theorem code_eq (L : J → I → K) (a b : Code K I) :
    code L a = code L b ↔ AffineEq L a.phase b.phase :=
  ⟨@Quotient.exact _ (phaseSetoid L) a b,@Quotient.sound _ (phaseSetoid L) a b⟩

lemma state_induction {P : States L → Prop} (x : States L)
    (h : ∀ a, P (code L a)) : P x :=
  Quotient.inductionOn x h

instance statesZero : Zero (States L) := ⟨code L (blank K I)⟩

instance statesAdd : Add (States L) where
  add := Quotient.map₂ (sc := phaseSetoid L) Code.sum (by
    intro x x' hx y y' hy
    exact AffineEq.join hx hy)

lemma code_sum (L : J → I → K) (a b : Code K I) :
    code L a + code L b = code L (a.sum b) := rfl

lemma code_comm (L : J → I → K) (a b : Code K I) :
    code L a + code L b = code L b + code L a := by
  rw [code_sum,code_sum,code_eq]
  refine ⟨LinearEquiv.prodComm K a.space b.space,0,congrArg (cls L) ?_⟩
  funext w
  change together a.phase b.phase w = _
  change _ = together b.phase a.phase (fun i => (w i).swap + 0)
  simp only [together,add_zero]
  exact add_comm _ _

lemma code_left (L : J → I → K) (a : Code K I) : 0 + code L a = code L a := by
  change code L ((blank K I).sum a) = _
  rw [code_eq]
  let : Unique (blank K I).space := inferInstanceAs (Unique (Fin 0 → K))
  refine ⟨LinearEquiv.uniqueProd,0,congrArg (cls L) ?_⟩
  funext w
  change together (0 : Phase I (Fin 0 → K)) a.phase w = _
  simp [affine,Code.sum,together,blank]
  rfl

lemma code_assoc (L : J → I → K) (a b c : Code K I) :
    code L a + code L b + code L c = code L a + (code L b + code L c) := by
  rw [code_sum,code_sum,code_sum,code_sum,code_eq]
  refine ⟨LinearEquiv.prodAssoc _ _ _ _,0,congrArg (cls L) ?_⟩
  funext w
  change together (together a.phase b.phase) c.phase w =
    together a.phase (together b.phase c.phase) (fun i =>
      ((w i).1.1,((w i).1.2,(w i).2)) + 0)
  simp [together,add_assoc]

instance statesMonoid : AddCommMonoid (States L) where
  add_assoc x y z := Quotient.inductionOn₃ x y z (code_assoc L)
  add_comm x y := Quotient.inductionOn₂ x y (code_comm L)
  zero_add x := state_induction (P := fun y => 0+y=y) x (code_left L)
  add_zero x := state_induction (P := fun y => y+0=y) x (fun a => (code_comm L a (blank K I)).trans (code_left L a))
  nsmul := nsmulRec

end
end PhasePrices.Parity
