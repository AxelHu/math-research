module
public import CommutingLifts.BicumulantsCuts
public import CommutingLifts.BicumulantsWedge

/-!
# Color partitions on both axes over a common parameter ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions

def block {C : Type*} {h : ℕ} (c : C → Clr h) (p : Part h) (i : C) : Clr h :=
  (Quotient.mk p (c i)).out

theorem block_iff {C : Type*} {h : ℕ} (c : C → Clr h) (p : Part h) (i j : C) :
    block c p i = block c p j ↔ p (c i) (c j) := by
  constructor
  · intro h
    have he := congrArg (Quotient.mk p) h
    unfold block at he
    rw [Quotient.out_eq,Quotient.out_eq] at he
    exact Quotient.exact he
  · intro h
    exact congrArg Quotient.out (Quotient.sound h : Quotient.mk p (c i) = Quotient.mk p (c j))

theorem block_finer {C : Type*} {h : ℕ} (c : C → Clr h) {p q : Part h} (h : p ≤ q) :
    Line.finer (block c p) (block c q) :=
  fun _ _ he => (block_iff _ _ _ _).mpr (h ((block_iff _ _ _ _).mp he))

structure Painted (B C H : Type*) [LE C] [LE H] (h v : ℕ) extends Shape B C H where
  horizontal : C → Clr h
  vertical : H → Clr v

abbrev Param (C H K : Type*) [CommRing K] := MvPolynomial (C ⊕ H) K

namespace Painted
open Restrictions MvPolynomial

variable {B C H K : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h v : ℕ} (S : Painted B C H h v)

def diagrams (p : Part h × Part v) : Packed B (Clr h × Clr v) :=
  S.packed (block S.horizontal p.1) (block S.vertical p.2)

def families (K : Type*) [CommRing K] (p : Part h × Part v) :
    Board B (Clr h × Clr v) (Param C H K) :=
  S.board (block S.horizontal p.1) (block S.vertical p.2)
    (fun i => X (.inl i)) (fun j => X (.inr j))

variable [Field K]

theorem refine {p q : Part h × Part v} (hl : p ≤ q) :
    (S.families K p).Refines (S.families K q) :=
  S.refines _ _ _ _ _ _ (block_finer S.horizontal hl.1) (block_finer S.vertical hl.2)

theorem ne [Fintype B] (p : Part h × Part v) : (S.families K p).denom ≠ 0 :=
  S.nonzero _ _ _ _ (MvPolynomial.X_injective.comp Sum.inl_injective)
    (MvPolynomial.X_injective.comp Sum.inr_injective)

end Painted

end Bicumulants

end
end CommutingLifts
