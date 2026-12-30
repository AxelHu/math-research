module
public import CommutingLifts.PetersonJetsBaseBott
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.Linarith

/-!
# Placement of the two remainders and exclusion of exceptional poles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PetersonJets

open Finset
open scoped Classical

namespace Remainder

/-- Route the second sign to the last position when the signs agree. -/
def front (e f : ℤ) : ℤ := if e = f ∧ e ≠ 0 then e else e + f
def back (e f : ℤ) : ℤ := if e = f ∧ e ≠ 0 then f else 0

theorem balanced {e f : ℤ} (he : -1 ≤ e ∧ e ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) :
    front e f + back e f = e+f ∧
    -1 ≤ front e f ∧ front e f ≤ 1 ∧ -1 ≤ back e f ∧ back e f ≤ 1 ∧
    -1 ≤ front e f - back e f ∧ front e f - back e f ≤ 1 := by
  unfold front back
  split <;> omega

/-- In the two non-geometric rows of the table, each degree fits every colour. -/
theorem endpoints {m x e c : ℤ} (he : -1 ≤ e ∧ e ≤ 1)
    (hc : c = x ∨ c = x-e) :
    (c < m → x ≤ m ∧ x ≤ m+e ∧ 2*x ≤ 3*m+e-x) ∧
    (2*m < c → 3*m+e-x ≤ m ∧ 3*m+e-x ≤ m+e ∧ 2*(3*m+e-x) ≤ x) := by
  omega

/-- Bounds along both boundary curves, including the signed shift. -/
theorem orders {m x e : ℤ} (i : Bool) :
    let c := x - if i then e else 0
    let u := 2*m-c
    let v := c-m
    u+2*v+(if i then e else 0) = x ∧
    2*u+v+(if i then 0 else e) = 3*m+e-x ∧
    (m ≤ c ∧ c ≤ 2*m → 0 ≤ u ∧ 0 ≤ v) := by
  cases i <;> simp <;> omega

/-- Taking torus invariants tests the four totals exactly, even with shifted weights. -/
theorem torus {m x y z e f : ℤ} (hs : x+y+z = 3*m+e+f) :
    (-x + front e f = -y ∧ -z + back e f = -y) ↔
    x = m + front e f ∧ y = m ∧ z = m + back e f := by
  unfold front back
  split <;> omega

/-- The two base twists after the centre correction. Each boundary is hit
zero or one times. This includes the endpoint rows without auxiliary flags. -/
theorem degrees {e f a b : ℤ} (he : -1 ≤ e ∧ e ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1)
    (ha : a = 0 ∨ a = e) (hb : b = 0 ∨ b = f) :
    let x := a + (if e = f ∧ e ≠ 0 then 0 else b) - front e f
    let y := if e = f ∧ e ≠ 0 then b else 0
    x ≤ 1 ∧ y ≤ 1 ∧ x+y ≤ 1 := by
  unfold front
  split <;> omega

theorem no_poles {x y p q : ℤ} (hb : x ≤ 1 ∧ y ≤ 1 ∧ x+y ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h₁ : 0 < p → 2*p-q ≤ x) (h₂ : 0 < q → 2*q-p ≤ y) :
    p = 0 ∧ q = 0 := by
  omega

/-- At the zero matrix both twists are negative for a nonzero pole. -/
theorem zero_matrix {e f p : ℤ} (he : -1 ≤ e ∧ e ≤ 1)
    (hf : -1 ≤ f ∧ f ≤ 1) (hp : 0 < p) :
    -front e f - 2*p < 0 ∧ -2*p < 0 := by
  have h := balanced he hf
  omega

end Remainder

namespace Jump

theorem per_column {d δ : ℤ} (hd : 2 ≤ d) :
    4 * (δ * (d-1-δ)) + 2 ≤ d * (d-1) := by
  by_cases h : d = 2
  · subst d
    rcases le_or_gt δ 0 with h|h
    · nlinarith [sq_nonneg δ]
    · have h₁ : 1 ≤ δ := by omega
      nlinarith [sq_nonneg (δ-1)]
  · have h₁ : 3 ≤ d := by omega
    nlinarith [sq_nonneg (2*δ+1-d)]

end Jump

end PetersonJets

end
end CommutingLifts
