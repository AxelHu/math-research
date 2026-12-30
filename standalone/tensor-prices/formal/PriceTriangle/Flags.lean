module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Adding two flags without paying extra dimension

For decreasing flags P and Q the level n of the sum filtration contains
every intersection P i ∩ Q (n - i). We truncate to the first N levels.
The cost is the sum of the dimensions there. Rather than choosing a basis
adapted to both flags, we telescope one column of intersections at a time.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle

open Finset Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A descending flag whose level zero is the entire space. -/
structure Flag (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  atLevel : ℕ → Submodule K V
  zero : atLevel 0 = ⊤
  anti : Antitone atLevel

namespace Flag

instance : CoeFun (Flag K V) (fun _ => ℕ → Submodule K V) :=
  ⟨Flag.atLevel⟩

/-- Total dimension at positive integer levels through N. -/
def cost (P : Flag K V) (N : ℕ) : ℕ := ∑ i ∈ range N, finrank K (P (i+1))

variable (P Q : Flag K V)

/-- Cumulative sum of intersection spaces through column k, at level n. -/
def columns : ℕ → ℕ → Submodule K V
  | 0, n => Q n
  | k+1, n => columns k n ⊔ (P (k+1) ⊓ Q (n-(k+1)))

theorem columns_anti (k : ℕ) : Antitone (P.columns Q k) := by
  induction k with
  | zero => exact Q.anti
  | succ k ih =>
    intro a b hab
    exact sup_le_sup (ih hab) (inf_le_inf_left _ (Q.anti (Nat.sub_le_sub_right hab _)))

theorem columns_contain {i k : ℕ} (hik : i ≤ k) (n : ℕ) :
    P i ⊓ Q (n-i) ≤ P.columns Q k n := by
  induction k with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact inf_le_right
  | succ k ih =>
    rw [columns]
    by_cases h : i = k+1
    · subst i
      exact le_sup_right
    exact le_sup_of_le_left (ih (by omega))

/-- Sum filtration through N columns. -/
def combine (N : ℕ) : Flag K V where
  atLevel := P.columns Q N
  zero := by
    have h := P.columns_contain Q (Nat.zero_le N) 0
    simp only [Nat.sub_zero,P.zero,Q.zero,inf_idem] at h
    exact top_unique h
  anti := P.columns_anti Q N

theorem mem_combine {u : V} {i j n N : ℕ} (hn : n ≤ N) (h : n ≤ i+j)
    (hp : u ∈ P i) (hq : u ∈ Q j) : u ∈ P.combine Q N n := by
  have h₁ : min i n ≤ N := by omega
  apply P.columns_contain Q h₁ n
  exact ⟨P.anti (min_le_left _ _) hp, Q.anti (by omega : n - min i n ≤ j) hq⟩

variable [FiniteDimensional K V]

theorem column_increment (k n : ℕ) :
    finrank K (P.columns Q (k+1) (n+1)) +
        finrank K ↥(P (k+1) ⊓ Q ((n+1)-k)) ≤
    finrank K (P.columns Q k (n+1)) +
        finrank K ↥(P (k+1) ⊓ Q (n-k)) := by
  rw [columns, Nat.succ_sub_succ_eq_sub]
  let U := P.columns Q k (n+1)
  let W := P (k+1) ⊓ Q (n-k)
  have hin : P (k+1) ⊓ Q ((n+1)-k) ≤ U ⊓ W := by
    refine le_inf ?_ (inf_le_inf_left _ (Q.anti (by omega)))
    exact (inf_le_inf_right _ (P.anti (Nat.le_succ k))).trans
      (P.columns_contain Q (le_refl k) (n+1))
  exact (Nat.add_le_add_left (Submodule.finrank_mono hin) _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq U W)

theorem column_telescope (k N : ℕ) :
    (∑ n ∈ range N, finrank K (P.columns Q (k+1) (n+1))) +
      finrank K ↥(P (k+1) ⊓ Q (N-k)) ≤
    (∑ n ∈ range N, finrank K (P.columns Q k (n+1))) + finrank K (P (k+1)) := by
  induction N with
  | zero =>
    simp only [range_zero,sum_empty,zero_add]
    exact Submodule.finrank_mono inf_le_left
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ]
    have h := P.column_increment Q k N
    omega

theorem columns_bound (k N : ℕ) :
    (∑ n ∈ range N, finrank K (P.columns Q k (n+1))) ≤ Q.cost N + P.cost k := by
  induction k with
  | zero => simp [cost, columns]; exact le_rfl
  | succ k ih =>
    have h := P.column_telescope Q k N
    have he : P.cost (k+1) = P.cost k + finrank K (P (k+1)) := sum_range_succ _ _
    rw [he]
    omega

theorem combine_cost (N : ℕ) :
    (P.combine Q N).cost N ≤ P.cost N + Q.cost N := by
  rw [add_comm]
  exact P.columns_bound Q N N

end Flag
end PhasePrices.Triangle
