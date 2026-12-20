import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
Boolean lattice inversion at an arbitrary finite set of labels.
The edge (i,T) records choosing i while exactly T remains.
-/

noncomputable section
namespace ThreeIndicators.Priority
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def edges (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × Finset ι) :=
  univ.filter fun e => e.1 ∈ e.2

theorem edges_sum (f : ι × Finset ι → ℝ) :
    ∑ e ∈ edges ι, f e = ∑ i : ι, ∑ T : Finset ι, if i ∈ T then f (i,T) else 0 := by
  rw [edges,sum_filter,Fintype.sum_prod_type]

def alternating (f : Finset ι → ℝ) (T : Finset ι) :=
  ∑ U : Finset ι, if T ⊆ U then (-1:ℝ)^(U.card-T.card)*f U else 0

theorem interval_sum (S U : Finset ι) :
    ∑ T : Finset ι, (if S ⊆ T ∧ T ⊆ U then (-1:ℝ)^(U.card-T.card) else 0) =
      if S = U then 1 else 0 := by
  by_cases h : S ⊆ U
  · have hs : (U \ S = ∅) ↔ S = U := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h' => Subset.antisymm h h',by rintro rfl; exact Subset.rfl⟩
    have he : ∑ L ∈ (U \ S).powerset, (-1:ℝ)^L.card = if S = U then 1 else 0 := by
      simp only [← hs]
      exact_mod_cast (sum_powerset_neg_one_pow_card (x := U \ S))
    rw [← he,← sum_filter]
    refine sum_bij (fun T _ => U \ T) ?_ ?_ ?_ ?_
    · intro T ht
      exact mem_powerset.mpr (sdiff_subset_sdiff Subset.rfl (mem_filter.mp ht).2.1)
    · intro T ht V hv heq
      have he' := congrArg (fun L => U \ L) heq
      simpa only [Finset.sdiff_sdiff_eq_self (mem_filter.mp ht).2.2,
        Finset.sdiff_sdiff_eq_self (mem_filter.mp hv).2.2] using he'
    · intro L hL
      have hh := mem_powerset.mp hL
      refine ⟨U \ L,mem_filter.mpr ⟨mem_univ _,?_,sdiff_subset⟩,
        Finset.sdiff_sdiff_eq_self (hh.trans sdiff_subset)⟩
      intro i hi
      exact mem_sdiff.mpr ⟨h hi,fun hl => (mem_sdiff.mp (hh hl)).2 hi⟩
    · intro T ht
      rw [card_sdiff_of_subset (mem_filter.mp ht).2.2]
  · rw [if_neg (show S ≠ U by rintro rfl; exact h Subset.rfl)]
    exact sum_eq_zero fun T _ => if_neg (fun hh => h (hh.1.trans hh.2))

theorem inversion (f : Finset ι → ℝ) (S : Finset ι) :
    ∑ T : Finset ι, (if S ⊆ T then alternating f T else 0) = f S := by
  calc
    _ = ∑ T : Finset ι, ∑ U : Finset ι,
        (if S ⊆ T ∧ T ⊆ U then (-1:ℝ)^(U.card-T.card) else 0)*f U := by
      apply sum_congr rfl
      intro T _
      by_cases h : S ⊆ T <;> simp [alternating,h,ite_mul]
    _ = ∑ U : Finset ι, (if S = U then (1:ℝ) else 0)*f U := by
      rw [sum_comm]
      exact sum_congr rfl fun U _ => by rw [← sum_mul,interval_sum]
    _ = f S := by simp

end ThreeIndicators.Priority
