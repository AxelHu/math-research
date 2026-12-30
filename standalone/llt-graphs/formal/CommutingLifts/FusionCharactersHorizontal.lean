module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic

/-!
# Cumulative form of switching two horizontal strips
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- Rows are numbered from zero and padded by zeros.
The local identities make sense even for unbounded signed arrays. -/
abbrev Row := ℕ → ℤ

def Horizontal (x y : Row) : Prop := ∀ j, x j ≤ y j ∧ y (j+1) ≤ x j

def before (u : Row) : Row
  | 0 => 0
  | j+1 => u j

def overlap (x z : Row) (j : ℕ) : ℤ := max (z (j+1) - x j) 0

/-- The Bender--Knuth involution at the middle partition. -/
def toggle (x y z : Row) (j : ℕ) : ℤ :=
  x j + z j - y j + overlap x z j - before (overlap x z) j

variable {x y z : Row}

theorem toggle_twice (x y z : Row) : toggle x (toggle x y z) z = y := by
  ext j
  unfold toggle
  omega

theorem toggle_interval (x y z : Row) (j : ℕ) :
    toggle x y z (j+1) = min (x j) (z (j+1)) + max (x (j+1)) (z (j+1+1)) - y (j+1) := by
  simp only [toggle, before, overlap]
  omega

theorem toggle_top (x y z : Row) :
    toggle x y z 0 = z 0 + max (x 0) (z (0+1)) - y 0 := by
  simp only [toggle, before, overlap]
  omega

theorem toggle_horizontal (ha : Horizontal x y) (hb : Horizontal y z) :
    Horizontal x (toggle x y z) ∧ Horizontal (toggle x y z) z := by
  have intervals (j : ℕ) :
      x j ≤ toggle x y z j ∧ toggle x y z j ≤ z j ∧ z (j+1) ≤ toggle x y z j := by
    have h := ha j
    have k := hb j
    cases j with
    | zero => rw [toggle_top]; omega
    | succ j =>
      rw [toggle_interval]
      have l := ha j
      change x (j+1) ≤ _ ∧ _ ≤ z (j+1) ∧ z (j+1+1) ≤ _
      omega
  constructor
  · intro j
    refine ⟨(intervals j).1, ?_⟩
    rw [toggle_interval]
    have h := ha (j+1)
    have k := hb (j+1)
    omega
  · exact fun j => (intervals j).2

/-- Number of cells in the first n rows of a strip. -/
def mass (x y : Row) (n : ℕ) := ∑ j ∈ range n, (y j - x j)

theorem mass_add (x y z : Row) (n : ℕ) :
    mass x z n = mass x y n + mass y z n := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by omega

theorem mass_succ (x y : Row) (n : ℕ) :
    mass x y (n+1) = mass x y n + (y n - x n) :=
  sum_range_succ _ _

theorem mass_first (x y z : Row) (n : ℕ) :
    mass x (toggle x y z) n = mass y z n + before (overlap x z) n := by
  induction n with
  | zero => simp [mass, before]
  | succ n ih =>
    rw [mass_succ, mass_succ, ih]
    simp only [toggle, before]
    omega

theorem mass_second (x y z : Row) (n : ℕ) :
    mass (toggle x y z) z n = mass x y n - before (overlap x z) n := by
  have h := mass_add x (toggle x y z) z n
  rw [mass_first, mass_add x y z] at h
  omega

end FusionCharacters

end
end CommutingLifts
