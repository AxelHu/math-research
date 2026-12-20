import ProjectiveMultipliers.Features
import ProjectiveMultipliers.FiniteTable
import ProjectiveMultipliers.FivePowers
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Specialization of finite positive evaluation tables to determinant-one
complex matrices. The tests see both the trace square and two directions. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix
open scoped ComplexConjugate

abbrev Lift := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev Vec := Fin 2 → ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev mat (g : Lift) : Mat := ↑g

def wedge (v w : Vec) : ℂ := v 0 * w 1 - v 1 * w 0

def traceSq (g : Lift) : ℂ := (mat g).trace ^ 2

def moves (g : Lift) (v : Vec) : ℂ := wedge (mat g *ᵥ v) v

def probe (X : Lift) (v w : Vec) (g : Lift) : ℂ :=
  (traceSq (X*g) - conj (traceSq (X*g))) * (moves (X*g) v * moves (X*g) w)

def entries (i : Entry) (g : Lift) := mat g i.1 i.2

def barEntries (i : Entry) (g : Lift) := conj (entries i g)

private theorem linear_entry (X : Lift) (i j : Fin 2) :
    (fun h : Lift => mat (X*h) i j) ∈ forms entries 1 := by
  simp only [mat, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact (forms entries 1).add_mem
    ((forms entries 1).smul_mem (mat X i 0) (entry_mem entries (0,j)))
    ((forms entries 1).smul_mem (mat X i 1) (entry_mem entries (1,j)))

private theorem linear_conj (X : Lift) (i j : Fin 2) :
    (fun h : Lift => conj (mat (X*h) i j)) ∈ forms barEntries 1 := by
  simp only [mat, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    map_add, map_mul]
  exact (forms barEntries 1).add_mem
    ((forms barEntries 1).smul_mem (conj (mat X i 0)) (entry_mem barEntries (0,j)))
    ((forms barEntries 1).smul_mem (conj (mat X i 1)) (entry_mem barEntries (1,j)))

private theorem right_scale {f : Lift → ℂ} (b : ℂ) (hf : f ∈ forms entries 1) :
    (fun g => f g * b) ∈ forms entries 1 := by
  simp only [mul_comm _ b]
  exact (forms entries 1).smul_mem b hf

private theorem linear_vec (X : Lift) (v : Vec) (i : Fin 2) :
    (fun g : Lift => (mat (X*g) *ᵥ v) i) ∈ forms entries 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (forms entries 1).add_mem (right_scale (v 0) (linear_entry X i 0))
    (right_scale (v 1) (linear_entry X i 1))

private theorem linear_moves (X : Lift) (v : Vec) :
    (fun g : Lift => moves (X*g) v) ∈ forms entries 1 :=
  (forms entries 1).sub_mem (right_scale (v 1) (linear_vec X v 0))
    (right_scale (v 0) (linear_vec X v 1))

theorem probe_mem (X : Lift) (v w : Vec) :
    probe X v w ∈ testSpace entries barEntries := by
  have ht : (fun g : Lift => (mat (X*g)).trace) ∈ forms entries 1 := by
    simp only [Matrix.trace_fin_two]
    exact (forms entries 1).add_mem (linear_entry X 0 0) (linear_entry X 1 1)
  have hu : (fun g : Lift => conj (mat (X*g)).trace) ∈ forms barEntries 1 := by
    simp only [Matrix.trace_fin_two, map_add]
    exact (forms barEntries 1).add_mem (linear_conj X 0 0) (linear_conj X 1 1)
  have h := test_mem ht hu (linear_moves X v) (linear_moves X w)
  change (fun g => (traceSq (X*g) - conj (traceSq (X*g))) *
    (moves (X*g) v * moves (X*g) w)) ∈ testSpace entries barEntries
  simp only [traceSq, map_mul, pow_two]
  exact h

/-- The table is independent of all three parameters of the test. -/
theorem matrix_table (S : Subsemigroup Lift) (hs : (S : Set Lift).Nonempty) :
    ∃ T : Set Lift, T ⊆ S ∧ T.Finite ∧ T.ncard ≤ 135 ∧
      ∀ (X : Lift) (v w : Vec),
        (∃ g ∈ Subgroup.closure (S : Set Lift), probe X v w g ≠ 0) →
        ∃ t ∈ T, probe X v w t ≠ 0 := by
  obtain ⟨T, hT, hfin, hbnd, h⟩ := positive_table S hs (testSpace entries barEntries)
  refine ⟨T, hT, hfin, hbnd.trans (testSpace_bound _ _), ?_⟩
  intro X v w
  apply h
  intro g
  have he : (fun t => probe X v w (g*t)) = probe (X*g) v w := by
    funext t
    simp only [probe, mul_assoc]
  rw [he]
  exact probe_mem _ _ _

end ProjectiveMultipliers
