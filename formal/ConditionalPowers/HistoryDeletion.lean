import ConditionalPowers.Histories
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A conditional exception inside a final cell is averaged with its
original mass. Only the prescribed-cell count incurs the number of
cells. This keeps the deletion rate of rare histories intact. -/
noncomputable section
namespace ConditionalPowers.HistoryDeletion
open Finset Real
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]

omit [Fintype I] in
theorem sum_by_cell (p : I→ℝ) (cell : I→C) (S : Finset I) :
    (∑ i∈S,p i)=∑ c,∑ i∈S.filter (fun i=>cell i=c),p i := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,mem_univ,if_true]

theorem conditional_error_average (p : I→ℝ) (cell : I→C) (S : Finset I)
    {δ : ℝ} (hδ : 0≤δ) (hp : ∑ i,p i≤1)
    (h : ∀ c, (∑ i∈S.filter (fun i=>cell i=c),p i) ≤
      δ*(∑ i with cell i=c,p i)) :
    (∑ i∈S,p i)≤δ := by
  calc
    _ = ∑ c,∑ i∈S.filter (fun i=>cell i=c),p i := sum_by_cell p cell S
    _ ≤ ∑ c,δ*(∑ i with cell i=c,p i) := sum_le_sum fun c _ => h c
    _ = δ*(∑ i,p i) := by rw [← mul_sum,← sum_by_cell]
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hδ

omit [Fintype I] in
theorem union_mass_bound [DecidableEq I] (p : I→ℝ) (hp : ∀ i,0≤p i)
    (S T U R : Finset I) (hR : R⊆S∪T∪U) :
    (∑ i∈R,p i)≤(∑ i∈S,p i)+(∑ i∈T,p i)+(∑ i∈U,p i) := by
  have H (A B : Finset I) : (∑ i∈A∪B,p i)≤(∑ i∈A,p i)+(∑ i∈B,p i) := by
    have hh := Finset.sum_union_inter (f:=p) (s₁:=A) (s₂:=B)
    have hpos : 0≤∑ i∈A∩B,p i := Finset.sum_nonneg fun i _ => hp i
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hR (fun i _ _=>hp i)).trans
    ((H (S∪T) U).trans (add_le_add (H S T) le_rfl))

/-- The rare marked-step and missed-deficient-test errors, and
the remaining constrained-history count, are disjointly budgeted
without assuming the actual events are disjoint. -/
theorem total_deletion [DecidableEq I] (p : I→ℝ) (cell : I→C)
    (marked missed counted deleted : Finset I) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i≤1)
    {a b c : ℝ} (hb : 0≤b)
    (hmarked : ∑ i∈marked,p i≤a)
    (hmiss : ∀ k, (∑ i∈missed.filter (fun i=>cell i=k),p i) ≤
       b*(∑ i with cell i=k,p i))
    (hcount : ∑ i∈counted,p i≤c)
    (hcover : deleted⊆marked∪missed∪counted) :
    (∑ i∈deleted,p i)≤a+b+c :=
  (union_mass_bound p hp marked missed counted deleted hcover).trans
    (add_le_add (add_le_add hmarked (conditional_error_average p cell missed hb hp1 hmiss)) hcount)

end ConditionalPowers.HistoryDeletion
