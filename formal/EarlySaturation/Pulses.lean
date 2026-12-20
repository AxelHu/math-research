import Mathlib.Data.Int.Basic

/-! The three-symbol restriction during a reversible two-row update. -/

namespace EarlySaturation

inductive Role where
  | helper
  | front
  | back
  deriving DecidableEq

open Role

/-- The previous output digit relative to its preset value, at a slot boundary. -/
def boundary (r : Role) (used : Bool) : ℤ :=
  if used then match r with
    | helper => 0
    | front => 1
    | back => -1
  else 0

def presetOne : Role → ℤ
  | front => 1
  | _ => 0

def presetTwo : Role → ℤ
  | back => 1
  | _ => 0

def storeOne (r : Role) (used take : Bool) : ℤ :=
  match r with
  | helper => if take then 1 else 0
  | front => if used || take then 0 else 1
  | back => if used then 1 else 0

def storeTwo (r : Role) (used take : Bool) : ℤ :=
  match r with
  | helper => 0
  | front => if used || take then 1 else 0
  | back => if used || take then 0 else 1

def chargeOne (r : Role) (take : Bool) : ℤ :=
  if take then match r with
    | helper => 1
    | front => -1
    | back => 0
  else 0

def chargeTwo (r : Role) (take : Bool) : ℤ :=
  if take then match r with
    | helper => 1
    | front => 0
    | back => -1
  else 0

def nextUsed (r : Role) (used take : Bool) : Bool :=
  match r with
  | helper => false
  | _ => used || take

def presetA (r : Role) (offered : Bool) : ℤ :=
  if r = helper ∧ offered = true then 1 else 0

abbrev Legal (a c : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ 1

/-- All possible previous histories are recorded by one bit. In particular
an offer may arrive after the data position was already used. -/
theorem slot_certificate (r : Role) (used offered take : Bool)
    (hr : r = helper → used = false)
    (ht : take = true → offered = true ∧ used = false) :
    Legal (presetA r offered - chargeOne r take) (storeOne r used take) ∧
    Legal (presetA r offered - chargeTwo r take) (storeTwo r used take) ∧
    storeOne r used take - presetOne r + boundary r used = chargeOne r take ∧
    storeTwo r used take - presetTwo r +
      (storeOne r used take - presetOne r) = chargeTwo r take ∧
    storeTwo r used take - presetTwo r = boundary r (nextUsed r used take) := by
  revert hr ht
  cases r <;> cases used <;> cases offered <;> cases take <;> decide

/-- A position in a later rank has both of its current and prior second digits zero.
Its first digit absorbs either sign, with the preset depending only on possible signs. -/
theorem waiting_position (g a : ℤ) (hg : -1 ≤ g ∧ g ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hp : g = 1 → a = 1) (hn : g = -1 → a = 0) :
    Legal (a - g) 0 := by
  unfold Legal
  omega

/-- The changes at an earlier rank cancel between successive rows. -/
theorem holding_position (c d : ℤ) (hc : 0 ≤ c ∧ c ≤ 1) :
    Legal 0 (1 - c) ∧ (1 - c) - (1 - d) + (c - d) = 0 := by
  unfold Legal
  omega

/-- A helper can be used repeatedly. A data bit in a legal history records
whether its slot was ever selected. -/
def finish (r : Role) (used : Bool) : List Bool → Bool
  | [] => used
  | b :: bs => finish r (nextUsed r used b) bs

theorem stored (r : Role) (bs : List Bool) (used : Bool)
    (hr : r = helper → used = false) :
    finish r used bs = true ↔ r ≠ helper ∧ (used = true ∨ true ∈ bs) := by
  induction bs generalizing used with
  | nil =>
    cases r <;> simp_all [finish]
  | cons b bs ih =>
    have hn : r = helper → nextUsed r used b = false := by
      intro h
      simp [h, nextUsed]
    rw [finish, ih _ hn]
    cases r <;> simp [nextUsed, or_assoc]

theorem terminal_bit (r : Role) (bs : List Bool) :
    boundary r (finish r false bs) ≠ 0 ↔ r ≠ helper ∧ true ∈ bs := by
  have h := stored r bs false (by simp)
  cases hv : finish r false bs <;> cases r <;> simp_all [boundary]

end EarlySaturation
