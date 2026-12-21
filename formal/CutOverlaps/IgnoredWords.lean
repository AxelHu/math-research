import CutOverlaps.HausdorffRate

/-! Rejected words can be placed in singleton cells without
changing the conditional entropy on the accepted set. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]

def isolate (R : Cells Ω) (E : Set Ω) : Cells Ω where
  atPoint x := if x ∈ E then R.atPoint x ∩ E else {x}
  mem x := by
    by_cases h : x ∈ E
    · rw [if_pos h]
      exact ⟨R.mem x,h⟩
    · simp [h]
  stable := by
    intro x y hy
    by_cases hx : x ∈ E
    · rw [if_pos hx] at hy
      rw [if_pos hy.2,if_pos hx,R.stable hy.1]
    · rw [if_neg hx] at hy
      rw [show y = x from hy]
  meas _ := (Set.toFinite _).measurableSet
  finite := Set.finite_range _

theorem isolate_score (μ : Measure Ω) (X R : Cells Ω) {E : Set Ω} {x : Ω} (hx : x ∈ E) :
    score μ E X (R.isolate E) x = score μ E X R x := by
  have e : E ∩ (R.atPoint x ∩ E) = E ∩ R.atPoint x := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,h.1⟩⟩
  simp only [score,pointCost,pair,isolate,if_pos hx]
  rw [←inter_assoc E (R.atPoint x ∩ E),e,inter_assoc]

theorem isolate_entropy (μ : Measure Ω) (X R : Cells Ω) (E : Set Ω) :
    entropy μ E X (R.isolate E) = entropy μ E X R := by
  apply setIntegral_congr_fun (Set.toFinite E).measurableSet
  exact fun _ hx => isolate_score μ X R hx

theorem accepted_entropy (μ : Measure Ω) [IsFiniteMeasure μ] (X R : Cells Ω)
    {E : Set Ω} (pos : 0 < μ.real E) :
    entropy (ProbabilityTheory.cond μ E) univ X (R.isolate E) =
      entropy (ProbabilityTheory.cond μ E) univ X R := by
  have h := isolate_entropy μ X R E
  rw [normalized_entropy μ (Set.toFinite E).measurableSet,
    normalized_entropy μ (Set.toFinite E).measurableSet] at h
  exact mul_left_cancel₀ pos.ne' h

end CutOverlaps.Cells
