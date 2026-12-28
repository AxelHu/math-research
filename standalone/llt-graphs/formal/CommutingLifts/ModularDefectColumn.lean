module
public import CommutingLifts.ModularDefectTrial

/-!
# Replacing successive terminal columns by weighted adjacent comparisons
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


/-- Indegrees in the given vertex order, starting at vertex 0. -/
structure Shape (n : ℕ) (d : ℕ → ℕ) : Prop where
  bound : ∀ j < n, d j ≤ j
  slope : ∀ i j, i < j → j < n → d j + i ≤ d i + j

variable {d : ℕ → ℕ}

theorem Shape.of_steps (hz : d 0 = 0)
    (hs : ∀ i, i + 1 < n → d (i+1) ≤ d i + 1) : Shape n d := by
  constructor
  · intro j
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      intro h
      have := hs j h
      have := ih (by omega)
      omega
  · intro i j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj h
      have := hs j h
      by_cases hi : i = j
      · subst i; omega
      have := ih (by omega) (by omega)
      omega

variable (d : ℕ → ℕ) (J t : ℕ)

/-- The first J columns are unchanged, column J retains its last t neighbors,
and each subsequent column is concentrated at its final pair. -/
def partialColumn (n : ℕ) (d : ℕ → ℕ) (J t : ℕ) : Board (Fin n) :=
  fun i j => if j.val ≤ J then
    if i < j ∧ j.val ≤ i.val + (if j.val = J then t else d j.val) then 1 else 0
    else if i.val+1 = j.val then d j.val else 0

def stage (n : ℕ) (d : ℕ → ℕ) (J : ℕ) := partialColumn n d J (d J)

def support (i j : Fin n) : Prop :=
  i < j ∧ (if j.val ≤ J then
    j.val ≤ i.val + (if j.val = J then t else d j.val)
    else i.val+1 = j.val)

variable {d J t} (hd : Shape n d) (ht : t ≤ d J)

include hd ht in
theorem support_interval : Stock.Interval (support (n := n) d J t) := by
  constructor
  · exact fun h => h.1
  intro i j k hij hjk hik _
  have := hd.slope j.val k.val hjk k.isLt
  unfold support at hik ⊢
  have hk : k.val ≤ J := by
    by_contra h
    rw [ite_eq_right h] at hik
    omega
  have hj : j.val < J := by omega
  rw [ite_eq_left hk] at hik
  rw [ite_eq_left hj.le,ite_eq_right hj.ne,ite_eq_left hk]
  by_cases e : k.val = J
  · subst J; simp only [ite_true] at hik ⊢; omega
  · rw [ite_eq_right e] at hik ⊢; omega

theorem missing (i j : Fin n) (h : i < j) (he : ¬ support d J t i j) :
    partialColumn n d J t i j = 0 := by
  unfold partialColumn
  simp only [support,h,true_and] at he ⊢
  split at he <;> simp_all

end Board

end ModularDefect

end
end CommutingLifts
