module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Reading coefficients from adjacent merges

A vacant position followed by a vacancy exposes the coefficient directly.
A vacant position followed by an occupied position exposes the sum of
the original coefficient and the coefficient after exchanging the two.
Moving the vacancy thus costs at most one error bound per step. With a
single vacancy the path closes, and its length is odd at every even
active order.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset Fin.CommRing

abbrev Sites (m : ℕ) := Finset (Fin m)

variable {m : ℕ} [NeZero m]

/-- Move the occupant of the successor of a back to a. -/
def move (a : Fin m) (S : Sites m) : Sites m :=
  insert a (S.erase (a+1))

theorem card_move {a : Fin m} {S : Sites m} (ha : a ∉ S) (hb : a+1 ∈ S) :
    (move a S).card = S.card := by
  rw [move,card_insert_of_notMem (notMem_mono (erase_subset _ _) ha),card_erase_add_one hb]

/-- The coefficient read from a merge at a, indexed by the representative
avoiding a. Both original placements are read before any change. -/
def read {R : Type*} [Add R] (y : Sites m → R) (a : Fin m) (S : Sites m) : R :=
  if a+1 ∈ S then y S + y (move a S) else y S

/-- All proper subsets, including inactive orders at zero weight. -/
def proper (m : ℕ) : Finset (Sites m) := univ.erase univ

end PhasePrices.Merge
