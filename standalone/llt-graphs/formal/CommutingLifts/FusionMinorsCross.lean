module
public import CommutingLifts.FusionMinorsChart
public import Mathlib.Data.Fintype.Basic

/-!
# The two resolutions of a crossing of unit chords
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Polygon

variable {n : ℕ}

abbrev Chord (n : ℕ) := Fin n × Fin n

def side (e : Chord n) (x : Fin n) : Bool :=
  decide (e.1 < x ∧ x ≤ e.2)

def bit (x y : Bool) : ℕ := if x = y then 0 else 1

def cut (e : Chord n) (x y : Fin n) : ℕ := bit (side e x) (side e y)

def arc (a b c d x : Fin n) : Fin 4 :=
  if a < x ∧ x ≤ b then 0
  else if b < x ∧ x ≤ c then 1
  else if c < x ∧ x ≤ d then 2
  else 3

def crossValue (x y : Fin 4) : ℕ :=
  bit (decide (x = 0 ∨ x = 1)) (decide (y = 0 ∨ y = 1)) +
  bit (decide (x = 1 ∨ x = 2)) (decide (y = 1 ∨ y = 2))

def resolved (s : Bool) (x y : Fin 4) : ℕ :=
  if s then
    bit (decide (x = 0)) (decide (y = 0)) + bit (decide (x = 2)) (decide (y = 2))
  else
    bit (decide (x ≠ 3)) (decide (y ≠ 3)) + bit (decide (x = 1)) (decide (y = 1))

def opposite (s : Bool) (x y : Fin 4) : Bool :=
  if s then decide ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1))
  else decide ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0))

theorem four_arcs :
    ∀ s x y, crossValue x y = resolved s x y + if opposite s x y then 2 else 0 := by
  decide

theorem either (x y : Fin 4) :
    ∃ s, opposite s x y = false := by
  revert x y
  decide

variable {a b c d : Fin n}

theorem sides (hab : a < b) (hbc : b < c) (hcd : c < d) (x : Fin n) :
    let t := arc a b c d x
    side (a,c) x = decide (t = 0 ∨ t = 1) ∧
    side (b,d) x = decide (t = 1 ∨ t = 2) ∧
    side (a,b) x = decide (t = 0) ∧
    side (c,d) x = decide (t = 2) ∧
    side (a,d) x = decide (t ≠ 3) ∧
    side (b,c) x = decide (t = 1) := by
  simp only [side, arc]
  split_ifs <;> simp <;> omega

def first (a b _c d : Fin n) (s : Bool) : Chord n :=
  if s then (a,b) else (a,d)

def second (_a b c d : Fin n) (s : Bool) : Chord n :=
  if s then (c,d) else (b,c)

theorem resolve (hab : a < b) (hbc : b < c) (hcd : c < d)
    (s : Bool) (x y : Fin n) :
    cut (a,c) x y + cut (b,d) x y =
      cut (first a b c d s) x y + cut (second a b c d s) x y +
        if opposite s (arc a b c d x) (arc a b c d y) then 2 else 0 := by
  obtain ⟨x1,x2,x3,x4,x5,x6⟩ := sides hab hbc hcd x
  obtain ⟨y1,y2,y3,y4,y5,y6⟩ := sides hab hbc hcd y
  cases s <;> simp only [first, second, Bool.false_eq_true, ite_false, ite_true, cut,
    x1,x2,x3,x4,x5,x6,y1,y2,y3,y4,y5,y6]
  · exact four_arcs false (arc a b c d x) (arc a b c d y)
  · exact four_arcs true (arc a b c d x) (arc a b c d y)

theorem decrease (hab : a < b) (hbc : b < c) (hcd : c < d) (s : Bool) :
    ∃ x y, opposite s (arc a b c d x) (arc a b c d y) = true := by
  cases s with
  | false =>
    refine ⟨b,d,?_⟩
    simp [arc, opposite, hab, hcd, not_le.mpr (lt_trans hbc hcd), not_le.mpr hcd]
  | true =>
    refine ⟨c,a,?_⟩
    simp [arc, opposite, hbc, not_le.mpr hbc, not_lt.mpr (le_of_lt hab),
      not_lt.mpr (le_of_lt (lt_trans hab hbc))]

def Adjacent (x y : Fin n) :=
  x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val + 1 = n ∧ y.val = 0) ∨ (y.val + 1 = n ∧ x.val = 0)

theorem preserve (hab : a < b) (hbc : b < c) (hcd : c < d)
    (s : Bool) {x y : Fin n} (h : Adjacent x y) :
    opposite s (arc a b c d x) (arc a b c d y) = false := by
  unfold Adjacent at h
  cases s <;> simp only [opposite, arc, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> first | rfl | omega

end Polygon

end FusionMinors

end
end CommutingLifts
