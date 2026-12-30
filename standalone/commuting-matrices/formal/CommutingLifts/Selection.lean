module
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Push

/-!
# Selections and their positions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset
open Fin.Embedding

variable {n l d e : ℕ}

/-- Selections of l distinct letters from an n-letter alphabet. -/
abbrev Word (n l : ℕ) := Fin l ↪ Fin n

/-- Higher priority means earlier in the word. Unused letters have priority zero. -/
def priority (w : Word n l) (i : Fin n) : ℕ := by
  classical
  exact if h : i ∈ Set.range w then l - (Classical.choose h).val else 0

theorem priority_at (w : Word n l) (k : Fin l) :
    priority w (w k) = l - k.val := by
  have h : w k ∈ Set.range w := ⟨k, rfl⟩
  rw [priority, dite_eq_left h, w.injective (Classical.choose_spec h)]

theorem priority_unused {w : Word n l} {i : Fin n} :
    priority w i = 0 ↔ i ∉ Set.range w := by
  constructor
  · rintro h ⟨k, rfl⟩
    rw [priority_at] at h
    omega
  · intro h
    rw [priority, dite_eq_right h]

theorem priority_le (w : Word n l) (i : Fin n) : priority w i ≤ l := by
  by_cases h : i ∈ Set.range w
  · obtain ⟨k, rfl⟩ := h
    rw [priority_at]
    omega
  · rw [priority_unused.mpr h]
    omega

def earlierStep (p : ℕ) := if p = 0 then 0 else p + 1

theorem earlierStep_lt_iff {p q : ℕ} : earlierStep p < earlierStep q ↔ p < q := by
  unfold earlierStep
  split_ifs <;> omega

theorem priority_snoc {w : Word n l} {i : Fin n} (hi : i ∉ Set.range w) (j : Fin n) :
    priority (snoc w hi) j = if j = i then 1 else earlierStep (priority w j) := by
  by_cases h : j = i
  · rw [ite_eq_left h, h]
    simpa only [snoc_last, Fin.val_last, Nat.add_sub_cancel_left] using
      priority_at (snoc w hi) (Fin.last l)
  rw [ite_eq_right h]
  by_cases hj : j ∈ Set.range w
  · obtain ⟨k, rfl⟩ := hj
    have he := priority_at (snoc w hi) k.castSucc
    rw [snoc_castSucc, Fin.val_castSucc] at he
    rw [he, priority_at, earlierStep]
    split <;> omega
  rw [priority_unused.mpr hj, show earlierStep 0 = 0 by rfl, priority_unused]
  rintro ⟨k, hk⟩
  induction k using Fin.lastCases with
  | last => rw [snoc_last] at hk; exact h hk.symm
  | cast t => rw [snoc_castSucc] at hk; exact hj ⟨t, hk⟩

theorem priority_cons {w : Word n l} {i : Fin n} (hi : i ∉ Set.range w) (j : Fin n) :
    priority (cons w hi) j = if j = i then l+1 else priority w j := by
  by_cases h : j = i
  · rw [ite_eq_left h, h]
    simpa using priority_at (cons w hi) 0
  rw [ite_eq_right h]
  by_cases hj : j ∈ Set.range w
  · obtain ⟨k, rfl⟩ := hj
    simpa [priority_at] using priority_at (cons w hi) k.succ
  rw [priority_unused.mpr hj, priority_unused]
  rintro ⟨k, hk⟩
  induction k using Fin.cases with
  | zero => exact h (by simpa using hk.symm)
  | succ t => exact hj ⟨t, by simpa using hk⟩

/-- Exchange two letters throughout the word. -/
def flipWord (w : Word n l) (i j : Fin n) : Word n l :=
  w.trans (Equiv.swap i j).toEmbedding

@[simp] theorem flipWord_apply (w : Word n l) (i j : Fin n) (t : Fin l) :
    flipWord w i j t = Equiv.swap i j (w t) := rfl

theorem priority_flip (w : Word n l) (i j k : Fin n) :
    priority (flipWord w i j) k = priority w (Equiv.swap i j k) := by
  by_cases h : Equiv.swap i j k ∈ Set.range w
  · obtain ⟨a, ha⟩ := h
    have he : flipWord w i j a = k := by rw [flipWord_apply, ha, Equiv.swap_apply_self]
    rw [← he, priority_at, flipWord_apply, Equiv.swap_apply_self, priority_at]
  rw [priority_unused.mpr h, priority_unused]
  rintro ⟨a, rfl⟩
  exact h ⟨a, by simp⟩

end Plane

end
end CommutingLifts
