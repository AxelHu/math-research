import CutOverlaps.SignalSites

/-! Joint readings of any finite family, including the empty
family, with the conditional entropy bounded by the sum. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Signal
open Cells

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (O : J → Cells Ω) (R : Cells Ω)

theorem bundle (S : Finset J) :
    ∃ Y : Cells Ω, (∀ x y, y ∈ Y.atPoint x ↔ ∀ i ∈ S, y ∈ (O i).atPoint x) ∧
      entropy μ univ Y R ≤ ∑ i ∈ S, entropy μ univ (O i) R := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨blank Ω,by simp,?_⟩
    have e : R.pair (blank Ω) = R := (Cells.pair_comm _ _).trans (pair_unit _)
    simp only [entropy,score,e,sub_self,integral_zero,Finset.sum_empty,le_refl]
  | @insert i S fresh ih =>
    obtain ⟨Y,reads,cost⟩ := ih
    refine ⟨(O i).pair Y,?_,?_⟩
    · intro x y
      simp only [pair,mem_inter_iff,reads,Finset.forall_mem_insert]
    rw [slice_chain μ MeasurableSet.univ,Finset.sum_insert fresh]
    exact add_le_add le_rfl ((entropy_mono μ MeasurableSet.univ Y (fst _ _)).trans cost)

variable [Fintype J]

def vector := (bundle μ O R Finset.univ).choose

theorem vector_read (x y : Ω) :
    y ∈ (vector μ O R).atPoint x ↔ ∀ i, y ∈ (O i).atPoint x := by
  simpa only [vector,Finset.mem_univ,forall_const] using
    ((bundle μ O R Finset.univ).choose_spec.1 x y)

theorem vector_price : entropy μ univ (vector μ O R) R ≤ ∑ i, entropy μ univ (O i) R :=
  (bundle μ O R Finset.univ).choose_spec.2

end CutOverlaps.Signal
