import CutOverlaps.StepProfit
import CutOverlaps.Forest
import CutOverlaps.SliceChain

/-! Exact telescoping over nested finite readings. The same information
source O is used at every step, without observing the test events. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {D C E : Set Ω} {O P Q W : Cells Ω}


theorem parent_information (O P Q : Cells Ω) :
    cmi μ Q O P = ∑ D ∈ P.parts, profit μ O Q D := by
  rw [cmi_symm,cmi,Decision.entropy_base μ O P,Decision.entropy_rows μ O P Q,
    ←Finset.sum_sub_distrib]
  rfl

theorem tree_information (O : Cells Ω) (R : ℕ → Cells Ω) (d : ℕ)
    (nest : ∀ i < d, (R (i+1)).refines (R i)) :
    (∑ i ∈ Finset.range d, cmi μ (R (i+1)) O (R i)) = cmi μ (R d) O (R 0) := by
  induction d with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,cmi_symm,cmi,absorbed
      (show (R 0).refines (R 0) from fun _ => Subset.rfl),sub_self]
  | succ d ih =>
    have le := nest d (Nat.lt_succ_self d)
    rw [Finset.sum_range_succ,ih (fun i hi => nest i (Nat.lt_succ_of_lt hi))]
    have start : (R d).refines (R 0) := by
      clear ih le
      suffices ∀ i ≤ d, (R i).refines (R 0) from this d le_rfl
      intro i hi
      induction i with
      | zero => exact fun _ => Subset.rfl
      | succ i step => exact (nest i (by omega)).trans (step (by omega))
    rw [cmi_symm,cmi_symm μ (R (d+1)),cmi_symm μ (R (d+1)),cmi,cmi,cmi,
      Cells.pair_comm (R 0),absorbed start,Cells.pair_comm (R d),absorbed le,
      Cells.pair_comm (R 0),absorbed (le.trans start)]
    ring

theorem tree_cost (R : ℕ → Cells Ω) (d : ℕ)
    (nest : ∀ i < d, (R (i+1)).refines (R i)) :
    (∑ i ∈ Finset.range d, entropy μ univ (R (i+1)) (R i)) =
      entropy μ univ (R d) (R 0) := by
  induction d with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,entropy,score,absorbed
      (show (R 0).refines (R 0) from fun _ => Subset.rfl),sub_self,integral_zero]
  | succ d ih =>
    have le := nest d (Nat.lt_succ_self d)
    rw [Finset.sum_range_succ,ih (fun i hi => nest i (Nat.lt_succ_of_lt hi))]
    have start : (R d).refines (R 0) := by
      clear ih le
      suffices ∀ i ≤ d, (R i).refines (R 0) from this d le_rfl
      intro i hi
      induction i with
      | zero => exact fun _ => Subset.rfl
      | succ i step => exact (nest i (by omega)).trans (step (by omega))
    have e := slice_chain μ MeasurableSet.univ (R d) (R (d+1)) (R 0)
    rw [Cells.pair_comm (R d),absorbed le,Cells.pair_comm (R 0),absorbed start] at e
    exact e.symm

theorem tree_price (O : Cells Ω) (R : ℕ → Cells Ω) (d : ℕ)
    (nest : ∀ i < d, (R (i+1)).refines (R i)) (last : W.refines (R d))
    {γ : ℝ} (fee : ℕ → ℝ) (step : ∀ i < d, γ * entropy μ univ (R (i+1)) (R i) ≤
      cmi μ (R (i+1)) O (R i) + fee i) :
    γ * entropy μ univ (R d) (R 0) ≤ cmi μ W O (R 0) + ∑ i ∈ Finset.range d, fee i := by
  rw [←tree_cost μ R d nest,Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.range d) (fun i hi => step i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib,tree_information μ O R d nest] at h
  exact h.trans (add_le_add (cmi_weaken μ ((Cells.snd _ _).trans last)) le_rfl)


end CutOverlaps.Dictionary.MetricCode
