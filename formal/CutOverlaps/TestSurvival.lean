import CutOverlaps.TrimProbability

/-! Lower bounds for correct tests and upper bounds for false
tests survive restriction on each individual word and continuation.
The event of restriction may depend on the entire path. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Grid

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B T E : Set Ω} {β δ : ℝ}

theorem true_test (mT : MeasurableSet T) (mB : MeasurableSet B)
    (hb : 0 ≤ β) (keep : (1-β/2) * μ.real B ≤ μ.real (T ∩ B))
    (trueRate : β * μ.real B ≤ μ.real (E ∩ B)) :
    β/2 * (ProbabilityTheory.cond μ T).real B ≤
      (ProbabilityTheory.cond μ T).real (E ∩ B) := by
  have low : μ.real (E ∩ B) ≤ μ.real (T ∩ (E ∩ B)) + μ.real (B \ T) := by
    have sub : E ∩ B ⊆ T ∩ (E ∩ B) ∪ (B \ T) := by
      intro x hx
      by_cases h : x ∈ T
      · exact Or.inl ⟨h,hx⟩
      exact Or.inr ⟨hx.2,h⟩
    exact (measureReal_mono sub).trans (measureReal_union_le _ _)
  have h : μ.real (B \ T) + μ.real (T ∩ B) = μ.real B := by
    rw [←measureReal_union (by exact disjoint_left.mpr fun _ x y => x.2 y.1)
      (mT.inter mB)]
    exact congrArg _ (by ext x; simp; tauto)
  have z := mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := μ) (show T ∩ B ⊆ B from inter_subset_right)) hb
  rw [conditional_real _ mT,conditional_real _ mT,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [keep,trueRate,low,h,z]) measureReal_nonneg

theorem false_test (mT : MeasurableSet T) (cap : β ≤ 1) (hδ : 0 ≤ δ)
    (keep : (1-β/2) * μ.real B ≤ μ.real (T ∩ B))
    (falseRate : μ.real (E ∩ B) ≤ δ * μ.real B) :
    (ProbabilityTheory.cond μ T).real (E ∩ B) ≤
      (2*δ) * (ProbabilityTheory.cond μ T).real B := by
  have half : (1/2) * μ.real B ≤ μ.real (T ∩ B) :=
    (mul_le_mul_of_nonneg_right (by linarith only [cap]) measureReal_nonneg).trans keep
  rw [conditional_real _ mT,conditional_real _ mT,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ((measureReal_mono inter_subset_right).trans
    (falseRate.trans ?_)) measureReal_nonneg
  linarith only [mul_le_mul_of_nonneg_left half hδ]

end CutOverlaps.Grid
