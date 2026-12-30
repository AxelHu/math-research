module
public import CommutingLifts.FusionBasesMatching
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# Counting strings with a prescribed unmatched weight in an adjacent shear
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace Matching

def pairCount (l : ℕ) (w : ℕ × ℕ) : ℕ := min (l-w.1) w.2

def connect (l : ℕ) (w : ℕ × ℕ) : ℕ × ℕ :=
  (pairCount l w, w.1 + w.2 - pairCount l w)

def disconnect (l : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  if q.2 ≤ l-q.1 then (q.2, q.1) else (l-q.1, q.2+2*q.1-l)

def Strings (l h : ℕ) := {q : ℕ × ℕ // q.1 ≤ min l h ∧ q.2 ≤ l+h-2*q.1}
def Positions (l h : ℕ) := {w : ℕ × ℕ // w.1 ≤ l ∧ w.2 ≤ h}

theorem connect_bounds (l h : ℕ) (w : ℕ × ℕ) (hw : w.1 ≤ l ∧ w.2 ≤ h) :
    (connect l w).1 ≤ min l h ∧ (connect l w).2 ≤ l+h-2*(connect l w).1 := by
  simp only [connect, pairCount]
  omega

theorem disconnect_bounds (l h : ℕ) (q : ℕ × ℕ)
    (hq : q.1 ≤ min l h ∧ q.2 ≤ l+h-2*q.1) :
    (disconnect l q).1 ≤ l ∧ (disconnect l q).2 ≤ h := by
  unfold disconnect
  split <;> simp only <;> omega

theorem disconnect_connect (l : ℕ) (w : ℕ × ℕ) (hw : w.1 ≤ l) :
    disconnect l (connect l w) = w := by
  unfold disconnect
  split <;> apply Prod.ext <;> simp only [connect, pairCount] at * <;> omega

theorem connect_disconnect (l : ℕ) (q : ℕ × ℕ) (hq : q.1 ≤ l) :
    connect l (disconnect l q) = q := by
  unfold disconnect
  split <;> apply Prod.ext <;> simp only [connect, pairCount] <;> omega

/-- Appending a column of length h to a string of length l.
The second output is the number of minuses after cancellation. -/
def clebsch (l h : ℕ) : Positions l h ≃ Strings l h where
  toFun w := ⟨connect l w.val, connect_bounds _ _ _ w.property⟩
  invFun q := ⟨disconnect l q.val, disconnect_bounds _ _ _ q.property⟩
  left_inv w := Subtype.ext (disconnect_connect _ _ w.property.1)
  right_inv q := Subtype.ext
    (connect_disconnect _ _ (Nat.le_trans q.property.1 (Nat.min_le_left _ _)))

theorem total_weight (l h : ℕ) (w : Positions l h) :
    ((clebsch l h) w).val.2 + ((clebsch l h) w).val.1 = w.val.1 + w.val.2 := by
  change (connect l w.val).2 + (connect l w.val).1 = _
  simp only [connect, pairCount]
  omega

theorem reaches (l h k : ℕ) (w : Positions l h) :
    (∃ a : ℕ, a+k = ((clebsch l h) w).val.2) ↔
      k + pairCount l w.val ≤ w.val.1 + w.val.2 := by
  have hsum := total_weight l h w
  change (∃ a : ℕ, a+k = (connect l w.val).2) ↔ _
  change (connect l w.val).2 + pairCount l w.val = _ at hsum
  constructor
  · rintro ⟨a, ha⟩
    omega
  · intro hk
    exact ⟨(connect l w.val).2-k, by omega⟩

end Matching

end FusionBases

end
end CommutingLifts
