import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Real

/-! A sublaw of a finite mixture can be allocated among the original
labels. Each label is weighted by the conditional **mass**, without
turning a fractional weight into an all-or-nothing decision. -/
noncomputable section
namespace ProductFibres.Splice
open MeasureTheory Set
open scoped ENNReal

variable {I X : Type*} [Fintype I] [MeasurableSpace X] {μ α : Measure X}

theorem split_law [IsFiniteMeasure μ] (ν : I → Measure X)
    (hm : μ = ∑ i, ν i) (ha : α ≤ μ) :
    ∃ ρ : I → Measure X, α = ∑ i, ρ i ∧ ∀ i, ρ i ≤ ν i := by
  haveI : IsFiniteMeasure α := isFiniteMeasure_of_le μ ha
  let h := α.rnDeriv μ
  refine ⟨fun i => (ν i).withDensity h, ?_, ?_⟩
  · have he := Measure.withDensity_rnDeriv_eq α μ (Measure.absolutelyContinuous_of_le ha)
    change μ.withDensity h = α at he
    rw [hm,← Measure.sum_fintype,withDensity_sum,Measure.sum_fintype] at he
    exact he.symm
  · intro i
    have hi : ν i ≤ μ := by
      rw [hm,← Measure.sum_fintype]
      exact Measure.le_sum ν i
    have hh : h ≤ᵐ[ν i] 1 := (Measure.rnDeriv_le_one_of_le ha).filter_mono (ae_mono hi)
    exact (withDensity_mono hh).trans_eq withDensity_one

/-- Fractional coarse weights, followed by arbitrary fine restrictions.
Every event estimate below uses the same output sublaw. -/
theorem reweight [IsFiniteMeasure μ] (p : I → ℝ≥0∞)
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (hm : μ = ∑ i, p i • ν i) (ha : α ≤ μ)
    (β : I → Measure X) (hb : ∀ i, β i ≤ ν i)
    {q : ℝ≥0∞} (hq : ∀ i, q ≤ β i univ) :
    ∃ ξ : Measure X, ξ ≤ μ ∧ α univ * q ≤ ξ univ ∧
      ∀ (S E : Set X) (B : ℝ≥0∞), (∀ i, β i S ≤ B) →
        (∀ i, ν i Eᶜ = 0 ∨ β i S = 0) → ξ S ≤ α E * B := by
  obtain ⟨ρ,hρ,hle⟩ := split_law (fun i => p i • ν i) hm ha
  have hw (i : I) : ρ i univ ≤ p i := by
    simpa [Measure.smul_apply] using hle i univ
  refine ⟨∑ i, ρ i univ • β i, ?_, ?_, ?_⟩
  · rw [hm]
    apply Measure.le_iff.mpr
    intro s _
    rw [Measure.finset_sum_apply,Measure.finset_sum_apply]
    apply Finset.sum_le_sum
    intro i _
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul' (hw i) (hb i s)
  · rw [hρ,Measure.finset_sum_apply,Measure.finset_sum_apply,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Measure.smul_apply]
    exact mul_le_mul_right (hq i) _
  · intro S E B hB hcover
    rw [hρ,Measure.finset_sum_apply,Measure.finset_sum_apply,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Measure.smul_apply,smul_eq_mul]
    rcases hcover i with he|hz
    · have hz : ρ i Eᶜ = 0 := by
        refine nonpos_iff_eq_zero.mp ((hle i Eᶜ).trans_eq ?_)
        rw [Measure.smul_apply,he,smul_zero]
      have hu : ρ i univ ≤ ρ i E := by
        simpa [hz] using measure_union_le (μ:=ρ i) E Eᶜ
      exact mul_le_mul' hu (hB i)
    · simp [hz]

end ProductFibres.Splice
