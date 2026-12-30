module
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-!
# Color lists on the two sides of a cut and the first unsolved range
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Colors

variable {r a b c x y : ℕ}

/-- Residues are numbered from 1 to r starting just after the cut. -/
def left (r a : ℕ) : Finset ℕ := Ioc (r-a) r

def right (c : ℕ) : Finset ℕ := Ioc 0 c

/-- On the right of a block of size b the list runs cyclically. -/
def far (r b c : ℕ) : Finset ℕ :=
  (Ioc 0 r).filter fun j => (j+r-b-1) % r < c

theorem adjacent (hr : c ≤ r) (ha : a ≤ r) :
    #(left r a ∩ right c) = a + c - r := by
  have f : left r a ∩ right c = Ioc (r-a) c := by
    ext t
    simp only [left, right, mem_inter, mem_Ioc]
    omega
  rw [f, Nat.card_Ioc]
  omega

theorem middle (hb : b ≤ r) (h : x+y < b) :
    left r (r-x) ∩ far r b (r-y) = Ioc x (b-y) ∪ Ioc b r := by
  ext i
  simp only [left, far, mem_filter, mem_inter, mem_union, mem_Ioc]
  by_cases hi : 1 ≤ i ∧ i ≤ r
  · by_cases q : i ≤ b
    · rw [Nat.mod_eq_of_lt (show i+r-b-1 < r by omega)]
      omega
    · rw [show i+r-b-1 = (i-b-1)+r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i-b-1 < r by omega)]
      omega
  · omega

theorem shared (hb : b ≤ r) (h : x+y < b) :
    #(left r (r-x) ∩ far r b (r-y)) = r-x-y := by
  rw [middle hb h, card_union_of_disjoint, Nat.card_Ioc, Nat.card_Ioc]
  · omega
  · rw [disjoint_left]
    intro i hi hj
    rw [mem_Ioc] at hi hj
    omega

theorem missing (hb : b ≤ r) (h : x+y < b) {i j : ℕ}
    (hi : i ∈ Ioc 0 b) (hj : j ∈ Ioc 0 b) :
    (i ∉ left r (r-x) ∧ j ∉ far r b (r-y)) ↔ i ≤ x ∧ b-y < j := by
  rw [mem_Ioc] at hi hj
  simp only [left, far, mem_filter, mem_Ioc]
  rw [Nat.mod_eq_of_lt (show j+r-b-1 < r by omega)]
  omega

theorem remaining (ha : a ≤ r) (hc : c ≤ r)
    (hs : 2*r < a+b+c) (ha' : r-a ≠ 0) (hc' : r-c ≠ 0) :
    0 < r-a ∧ 0 < r-c ∧ (r-a)+(r-c) < b := by omega

theorem one_missing (hb : b ≤ 4) (h : x+y < b) (hx : 0 < x) (hy : 0 < y) :
    x = 1 ∨ y = 1 := by omega

end Colors

end UnitCuts

end
end CommutingLifts
