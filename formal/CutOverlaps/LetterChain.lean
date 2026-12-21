import CutOverlaps.InformationChain

/-! Revealing a whole word on the information side, in order.
The previous readings of the past are retained throughout the
expansion. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : ℕ} {R A : ℕ → Cells Ω} {B Z W : Cells Ω}

theorem trace_first (next : ∀ i < m, R (i+1) = (R i).pair (A i)) :
    (R m).refines (R 0) := by
  induction m with
  | zero => exact fun _ => Subset.rfl
  | succ m ih =>
    rw [next m (by omega)]
    exact (fst _ _).trans (ih fun i hi => next i (by omega))

theorem trace_price (next : ∀ i < m, R (i+1) = (R i).pair (A i)) (seen : (R m).refines W)
    (B Z : Cells Ω) :
    cmi μ W Z ((R 0).pair B) ≤
      ∑ i ∈ Finset.range m, cmi μ (A i) Z ((R i).pair B) := by
  let F := fun i => entropy μ univ Z ((R i).pair B)
  have value : ∀ i < m, cmi μ (A i) Z ((R i).pair B) = F i - F (i+1) := by
    intro i hi
    unfold F
    rw [cmi_symm,cmi,regroup (R i) B (A i),next i hi]
  rw [Finset.sum_congr rfl (fun i hi => value i (Finset.mem_range.mp hi)),
    Finset.sum_range_sub',cmi_symm,cmi]
  exact sub_le_sub le_rfl (entropy_mono _ MeasurableSet.univ _
    (fun x _ h => ⟨⟨trace_first next x h.1,h.2⟩,seen x h.1⟩))

theorem letters (next : ∀ i < m, R (i+1) = (R i).pair (A i)) (seen : (R m).refines W)
    (nest : Z.refines B) (L H : ℕ → Cells Ω) {d error : ℝ}
    (profile : ∀ i < m, entropy μ univ (A i) ((R i).pair (L i)) -
      entropy μ univ (A i) ((R i).pair (H i)) ≤ d)
    (mistakes : (∑ i ∈ Finset.range m, (entropy μ univ (L i) ((R i).pair B) +
      entropy μ univ Z ((R i).pair (H i)))) ≤ error) :
    cmi μ W Z ((R 0).pair B) ≤ (m:ℝ)*d + error := by
  refine (trace_price μ next seen B Z).trans ?_
  have h : (m:ℝ)*d = ∑ _ ∈ Finset.range m, d := by simp
  rw [h]
  refine le_trans ?_ (add_le_add le_rfl mistakes)
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have e := letter_grid μ (A i) (R i) (L i) (H i) nest
  linarith only [e,profile i (Finset.mem_range.mp hi)]

end CutOverlaps.Cells
