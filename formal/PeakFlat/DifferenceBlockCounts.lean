import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! The two-block count for difference projections comes from the
nonzero adjoint coordinates summing to zero. For the identity it is
one. -/
noncomputable section
namespace PeakFlat.DifferenceBlockCounts
open Finset

variable {I V W : Type*} [Fintype I]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem at_least_two_from_zero_sum (B : I→W→L[ℝ] V)
    (hZero : ∀ x,∑ i,B i x=0) (hInj : ∀ x≠0,∃ i,B i x≠0) :
    ∀ x≠0,∃ G : Finset I,2≤G.card ∧ ∀ i∈G,B i x≠0 := by
  classical
  intro x hx
  obtain ⟨i,hi⟩ := hInj x hx
  have hj : ∃ j,j≠i ∧ B j x≠0 := by
    by_contra! h
    have H : ∑ j,B j x=B i x := Finset.sum_eq_single i
      (fun j _ hj=>h j hj) (fun hi=>False.elim (hi (mem_univ i)))
    exact hi (H.symm.trans (hZero x))
  obtain ⟨j,hij,hj⟩ := hj
  refine ⟨{i,j},by simp [Ne.symm hij],?_⟩
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl|hl
  · exact hi
  · have he := Finset.mem_singleton.mp hl
    simpa only [he] using hj

theorem at_least_one_for_identity :
    ∀ x : W,x≠0 → ∃ G : Finset Unit,1≤G.card ∧ ∀ i∈G,ContinuousLinearMap.id ℝ W x≠0 := by
  intro x hx
  exact ⟨{()},by simp,fun _ _=>hx⟩

#print axioms at_least_two_from_zero_sum
end PeakFlat.DifferenceBlockCounts
