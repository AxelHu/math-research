import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! The two integer matrices obtained by clearing one denominator.
Their action modulo five detects the first symbol on a single
specified vector, for words of arbitrary length. -/

namespace MobiusOverlaps.Normal

abbrev Triple (R : Type) := R × R × R

def seed (R : Type) [Zero R] [One R] : Triple R := (1,1,0)

/-- The false symbol is 5U, the true symbol is 5V₁. -/
def numerator {R : Type} [Ring R] (a : Bool) (v : Triple R) : Triple R :=
  if a then (3*v.1 + 4*v.2.2, 5*v.2.1, -4*v.1 + 3*v.2.2)
  else (5*v.1, 3*v.2.1 - 4*v.2.2, 4*v.2.1 + 3*v.2.2)

def orbit : List Bool → Triple ℤ
  | [] => seed ℤ
  | a :: w => numerator a (orbit w)

abbrev Residue := ZMod 5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def reduce (v : Triple ℤ) : Triple Residue := (v.1,v.2.1,v.2.2)

theorem reduce_step (a : Bool) (v : Triple ℤ) :
    reduce (numerator a v) = numerator a (reduce v) := by
  cases a <;> simp [reduce,numerator]

def rowU (v : Triple Residue) := v.2.1 + 2*v.2.2
def rowV (v : Triple Residue) := v.1 + 3*v.2.2

theorem first_line (v : Triple Residue) :
    numerator false v = (0,3*rowU v,4*rowU v) := by
  have five : (5 : Residue) = 0 := by decide
  simp only [numerator,Bool.false_eq_true,if_false,rowU,Prod.mk.injEq]
  refine ⟨by rw [five,zero_mul],?_,?_⟩
  · linear_combination (-2*v.2.2) * five
  · linear_combination (-v.2.2) * five

theorem second_line (v : Triple Residue) :
    numerator true v = (3*rowV v,0,rowV v) := by
  have five : (5 : Residue) = 0 := by decide
  simp only [numerator,if_true,rowV,Prod.mk.injEq]
  refine ⟨?_,by rw [five,zero_mul],?_⟩
  · linear_combination (-v.2.2) * five
  · linear_combination (-v.1) * five

theorem transition (v : Triple Residue) (a : Bool) :
    rowU (numerator a v) = (if a then 2*rowV v else rowU v) ∧
    rowV (numerator a v) = (if a then rowV v else 2*rowU v) := by
  have five : (5 : Residue) = 0 := by decide
  cases a
  · rw [first_line]
    simp only [rowU,rowV,Bool.false_eq_true,if_false]
    constructor <;> linear_combination (2*(v.2.1+2*v.2.2)) * five
  · rw [second_line]
    simp only [rowU,rowV,if_true]
    constructor
    · ring
    · linear_combination (v.1+3*v.2.2) * five

theorem survives (w : List Bool) :
    rowU (reduce (orbit w)) ≠ 0 ∧ rowV (reduce (orbit w)) ≠ 0 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have two : (2 : Residue) ≠ 0 := by decide
    rw [orbit,reduce_step,(transition _ a).1,(transition _ a).2]
    cases a
    · exact ⟨ih.1,mul_ne_zero two ih.1⟩
    · exact ⟨mul_ne_zero two ih.2,ih.2⟩

theorem first_symbol (a : Bool) (w : List Bool) :
    (reduce (orbit (a :: w))).1 = 0 ↔ a = false := by
  rw [orbit,reduce_step]
  cases a
  · simp [first_line]
  · rw [second_line]
    have three : (3 : Residue) ≠ 0 := by decide
    simpa only [Bool.true_eq_false,iff_false] using mul_ne_zero three (survives w).2

theorem not_divisible (w : List Bool) : reduce (orbit w) ≠ (0,0,0) := by
  intro h
  apply (survives w).1
  rw [h]
  simp [rowU]

end MobiusOverlaps.Normal
