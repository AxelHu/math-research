module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The exceptional three-row matching over F₅

The parameters are the common translation q (the last negative row)
and two relative coefficients u,v of the middle negative row. The
other thirteen coefficients are forced by the fifteen equalities.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Five

abbrev F := ZMod 5
abbrev Row := F × F × F
abbrev Table := (Fin 3 → Row) × (Fin 3 → Row)
abbrev Parameters := F × F × Row

def value (p : Row) (t : F) : F := p.1 + p.2.1 * t + p.2.2 * t ^ 2

/-- Columns 0,1,2,3,4, specified by images of the three rows. -/
def matching : Fin 5 → Fin 3 → Fin 3 :=
  ![![2,1,0], ![2,0,1], ![0,2,1], ![1,0,2], ![1,2,0]]

theorem bijective : ∀ t, Function.Bijective (matching t) := by decide +kernel

def Matched (x : Table) : Prop :=
  ∀ (t : Fin 5) (i : Fin 3), value (x.1 i) t = value (x.2 (matching t i)) t

def table (p : Parameters) : Table :=
  let u := p.1
  let v := p.2.1
  let q := p.2.2
  (![q + (0, 4*u + 3*v, u + 2*v), q + (3*u + 3*v, 4*u + 4*v, u + v),
      q + (2*u + v, 3*v, 2*u)],
   ![q + (2*u + v, 2*u, 4*u + 2*v), q + (3*u + 3*v, u, v), q])

def free (x : Table) : Parameters :=
  ((x.2 1).2.1 - (x.2 2).2.1, (x.2 1).2.2 - (x.2 2).2.2, x.2 2)

theorem free_table (p : Parameters) : free (table p) = p := by
  simp [free, table]

set_option maxHeartbeats 1600000 in
theorem table_matched (p : Parameters) : Matched (table p) := by
  intro t i
  fin_cases t <;> fin_cases i <;>
    simp [table, matching, value] <;> grind

set_option maxHeartbeats 2800000 in
theorem table_free (x : Table) (h : Matched x) : table (free x) = x := by
  have h00 : value (x.1 0) 0 = value (x.2 2) 0 := h 0 0
  have h01 : value (x.1 1) 0 = value (x.2 1) 0 := h 0 1
  have h02 : value (x.1 2) 0 = value (x.2 0) 0 := h 0 2
  have h10 : value (x.1 0) 1 = value (x.2 2) 1 := h 1 0
  have h11 : value (x.1 1) 1 = value (x.2 0) 1 := h 1 1
  have h12 : value (x.1 2) 1 = value (x.2 1) 1 := h 1 2
  have h20 : value (x.1 0) 2 = value (x.2 0) 2 := h 2 0
  have h21 : value (x.1 1) 2 = value (x.2 2) 2 := h 2 1
  have h22 : value (x.1 2) 2 = value (x.2 1) 2 := h 2 2
  have h30 : value (x.1 0) 3 = value (x.2 1) 3 := h 3 0
  have h31 : value (x.1 1) 3 = value (x.2 0) 3 := h 3 1
  have h32 : value (x.1 2) 3 = value (x.2 2) 3 := h 3 2
  have h40 : value (x.1 0) 4 = value (x.2 1) 4 := h 4 0
  have h41 : value (x.1 1) 4 = value (x.2 2) 4 := h 4 1
  have h42 : value (x.1 2) 4 = value (x.2 0) 4 := h 4 2
  clear h
  unfold value at *
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [free, table, Prod.ext_iff] <;> grind

/-- Explicit parametrization of every matched pair. -/
def solutions : Parameters ≃ {x : Table // Matched x} where
  toFun p := ⟨table p, table_matched p⟩
  invFun x := free x.val
  left_inv := free_table
  right_inv x := Subtype.ext (table_free x x.property)

end PhasePrices.Imaginary.Five
