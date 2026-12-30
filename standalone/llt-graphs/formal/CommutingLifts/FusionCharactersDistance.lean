module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Basic

/-!
# Deleting a vertex preserves the parity pseudometric
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Network

variable {ι : Type*}

/-- Complete distance data. Distinct vertices may have zero distance. -/
structure Closed (D : ι → ι → ℤ) (p : ι → ℤ) : Prop where
  symm : ∀ i j, D i j = D j i
  diag : ∀ i, D i i = 0
  tri : ∀ i j k, D i k ≤ D i j + D j k
  parity : ∀ i j, (D i j - p i + p j) % 2 = 0

/-- The vertex being deleted is none. -/
def Allowed (D : Option ι → Option ι → ℤ) (k : ℤ) : Prop :=
  0 ≤ k ∧ ∀ i : ι, k ≤ D (some i) none

def cut (D : Option ι → Option ι → ℤ) (k : ℤ) (i j : ι) : ℤ :=
  min (D (some i) (some j)) (D (some i) none + D (some j) none - 2*k)

theorem Closed.nonneg {D : ι → ι → ℤ} {p} (h : Closed D p) (i j : ι) :
    0 ≤ D i j := by
  have u := h.tri i j i
  rw [h.symm j i, h.diag i] at u
  omega

variable {D : Option ι → Option ι → ℤ} {p : Option ι → ℤ} {k : ℤ}

theorem Closed.cut_closed (h : Closed D p) (hk : Allowed D k) :
    Closed (cut D k) (fun i => p (some i)) := by
  constructor
  · intro i j
    unfold cut
    rw [h.symm (some i) (some j), Int.add_comm (D (some i) none)]
  · intro i
    unfold cut
    rw [h.diag]
    have he := hk.2 i
    omega
  · intro i j l
    have a := h.tri (some i) (some j) (some l)
    have b := h.tri (some i) (some j) none
    have c := h.tri (some l) (some j) none
    rw [h.symm (some l) (some j)] at c
    have d := hk.2 j
    unfold cut
    omega
  · intro i j
    have a := h.parity (some i) (some j)
    have b := h.parity (some i) none
    have c := h.parity (some j) none
    unfold cut
    omega

def Legal (d : ι → ι → ℤ) (e x : ι → ℤ) : Prop :=
  (∀ i, (x i - e i) % 2 = 0) ∧ ∀ i j, x i - x j ≤ d i j

/-- Inserting a vertex of value t. -/
def insertValue (x : ι → ℤ) (t : ℤ) : Option ι → ℤ
  | none => t
  | some i => x i

def lower (D : Option ι → Option ι → ℤ) (x : ι → ℤ) (i : ι) :=
  x i - D (some i) none

def upper (D : Option ι → Option ι → ℤ) (x : ι → ℤ) (i : ι) :=
  x i + D (some i) none

theorem Closed.insertion (h : Closed D p) (x : ι → ℤ) (t : ℤ) :
    Legal D p (insertValue x t) ↔
    (t-p none)%2 = 0 ∧
    (∀ i, (x i - p (some i))%2 = 0) ∧
    (∀ i j, x i - x j ≤ D (some i) (some j)) ∧
    (∀ i, lower D x i ≤ t) ∧ (∀ i, t ≤ upper D x i) := by
  constructor
  · rintro ⟨u,v⟩
    refine ⟨u none, fun i => u (some i), fun i j => v (some i) (some j), ?_, ?_⟩
    · intro i
      have a := v (some i) none
      simp only [insertValue] at a
      unfold lower
      omega
    · intro i
      have a := v none (some i)
      rw [h.symm none (some i)] at a
      simp only [insertValue] at a
      unfold upper
      omega
  · rintro ⟨u,v,w,a,b⟩
    constructor
    · rintro (_|i)
      · exact u
      · exact v i
    · rintro (_|i) (_|j)
      · simp [h.diag]
      · rw [h.symm none (some j)]
        have hb := b j
        unfold upper at hb
        simp only [insertValue]
        omega
      · have ha := a i
        unfold lower at ha
        simp only [insertValue]
        omega
      · exact w i j

end Network

end FusionCharacters

end
end CommutingLifts
