import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
Multiplicity of iterates of a finite-to-one map with finite critical locus.
No genus or growth assumptions enter the algebra of critical orbits.
-/

noncomputable section

namespace AnalyticOverlaps

open Function Finset

structure BranchData (X : Type*) where
  f : X → X
  e : X → ℕ
  positive : ∀ x, 0 < e x
  finiteFiber : ∀ y, {x | f x = y}.Finite
  finiteCritical : {x | 1 < e x}.Finite

namespace BranchData

variable {X : Type*} (D : BranchData X)

def mult (n : ℕ) (x : X) : ℕ := ∏ j ∈ range n, D.e (D.f^[j] x)

@[simp] theorem mult_zero (x : X) : D.mult 0 x = 1 := by
  simp [mult]

theorem mult_succ (n : ℕ) (x : X) :
    D.mult (n+1) x = D.mult n x * D.e (D.f^[n] x) := by
  exact prod_range_succ _ _

theorem mult_pos (n : ℕ) (x : X) : 0 < D.mult n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [mult_succ]; exact Nat.mul_pos ih (D.positive _)

theorem mult_mono (x : X) : Monotone (fun n => D.mult n x) := by
  exact monotone_nat_of_le_succ fun n => by
    change D.mult n x ≤ D.mult (n+1) x
    rw [mult_succ]
    exact Nat.le_mul_of_pos_right _ (D.positive _)

theorem critical_iff (n : ℕ) (x : X) :
    1 < D.mult n x ↔ ∃ j < n, 1 < D.e (D.f^[j] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      by_cases hc : 1 < D.e (D.f^[n] x)
      · exact ⟨n, Nat.lt_succ_self _, hc⟩
      have he : D.e (D.f^[n] x) = 1 := by
        have := D.positive (D.f^[n] x)
        omega
      rw [mult_succ, he, mul_one] at h
      obtain ⟨j, hj, hjc⟩ := ih.mp h
      exact ⟨j, by omega, hjc⟩
    · rintro ⟨j, hj, hjc⟩
      by_cases hjn : j < n
      · exact lt_of_lt_of_le (ih.mpr ⟨j, hjn, hjc⟩) (D.mult_mono x (Nat.le_succ _))
      obtain rfl : j = n := by omega
      rw [mult_succ]
      exact lt_of_lt_of_le hjc (Nat.le_mul_of_pos_left _ (D.mult_pos _ x))

theorem preimages {s : Set X} (hs : s.Finite) (n : ℕ) :
    {x | D.f^[n] x ∈ s}.Finite := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    refine (ih.biUnion (fun y _ => D.finiteFiber y)).subset ?_
    intro x hx
    refine Set.mem_iUnion.mpr ⟨D.f x, Set.mem_iUnion.mpr ⟨?_, rfl⟩⟩
    simpa only [Set.mem_setOf_eq, iterate_succ_apply] using hx

def fiber (n : ℕ) (y : X) : Finset X :=
  (D.preimages (Set.finite_singleton y) n).toFinset

@[simp] theorem mem_fiber {n : ℕ} {x y : X} :
    x ∈ D.fiber n y ↔ D.f^[n] x = y := by
  simp [fiber]

theorem finite_iterate_critical (n : ℕ) : {x | 1 < D.mult n x}.Finite := by
  refine ((range n).finite_toSet.biUnion (fun j _ =>
    D.preimages D.finiteCritical j)).subset ?_
  intro x hx
  obtain ⟨j, hj, hc⟩ := (D.critical_iff n x).mp hx
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hj, hc⟩⟩

def critical (n : ℕ) : Finset X := (D.finite_iterate_critical n).toFinset

@[simp] theorem mem_critical {n : ℕ} {x : X} :
    x ∈ D.critical n ↔ 1 < D.mult n x := by
  simp [critical]

end BranchData
end AnalyticOverlaps
