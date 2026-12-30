module
public import PriceParity.States

@[expose] public section

/-!
# Norm-system containment on phase classes

In characteristic two the partial norms form an idempotent join system.
In particular any positive multiple has the same norms.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def Under (x y : States L) : Prop :=
  Quotient.liftOn₂ x y (fun a b => Covered L a.phase b.phase) (by
    intro a b c d h k
    change AffineEq L a.phase c.phase at h
    change AffineEq L b.phase d.phase at k
    exact propext ⟨fun g => h.symm.covered.trans (g.trans k.covered),
      fun g => h.covered.trans (g.trans k.symm.covered)⟩)

lemma under_code (L : J → I → K) (a b : Code K I) :
    Under (code L a) (code L b) ↔ Covered L a.phase b.phase := Iff.rfl

variable {x y z : States L}

lemma Under.refl (x : States L) : Under x x := by
  induction x using state_induction with
  | h a => exact Covered.refl L a.phase

lemma Under.trans (h : Under x y) (g : Under y z) : Under x z := by
  induction x using state_induction with
  | h a =>
    induction y using state_induction with
    | h b =>
      induction z using state_induction with
      | h c => exact Covered.trans h g

lemma Under.left (x y : States L) : Under x (x+y) := by
  induction x using state_induction with
  | h a =>
    induction y using state_induction with
    | h b => exact Covered.left L a.phase b.phase

lemma Under.right (x y : States L) : Under y (x+y) := by
  rw [add_comm]
  exact .left _ _

lemma Under.included (h : Under x y) (z : States L) : Under x (y+z) :=
  h.trans (.left _ _)

lemma Under.multiple {m : ℕ} (hm : 0 < m) (x : States L) : Under x (m • x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [succ_nsmul]
  exact .right _ _

variable [CharP K 2]

theorem under_iff : Under (x+y) z ↔ Under x z ∧ Under y z := by
  induction x using state_induction with
  | h a =>
    induction y using state_induction with
    | h b =>
      induction z using state_induction with
      | h c => exact covered_iff

lemma Under.join (h : Under x z) (g : Under y z) : Under (x+y) z := under_iff.mpr ⟨h,g⟩

theorem Under.power (m : ℕ) (x : States L) : Under (m • x) x := by
  induction m with
  | zero =>
    rw [zero_smul]
    simpa using Under.left (0 : States L) x
  | succ m ih =>
    rw [succ_nsmul]
    exact ih.join (.refl _)

theorem Under.of_power {m : ℕ} (hm : 0 < m) (h : m • x = m • y) : Under x y :=
  (Under.multiple hm x).trans (by rw [h]; exact .power m _)


end
end PhasePrices.Parity
