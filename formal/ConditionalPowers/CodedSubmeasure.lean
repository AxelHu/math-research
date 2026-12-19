import ConditionalPowers.GridResidualTime
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.CodedSubmeasure
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Even with exact overlaps, a dominated coded submeasure can be
lifted back to the original addresses without changing its total mass. -/
theorem lift (μ : Measure X) [IsFiniteMeasure μ] (f:X→Z) (hf:Measurable f)
    (τ:Measure Z) [IsFiniteMeasure τ] (hle:τ≤μ.map f) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν≤μ ∧ ν.map f=τ ∧ ν.real univ=τ.real univ := by
  let ξ := μ.map f
  let g := τ.rnDeriv ξ
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have h1 : ∀ᵐ x ∂μ,(g ∘ f) x≤1 := ae_of_ae_map hf.aemeasurable (Measure.rnDeriv_le_one_of_le hle)
  let ν := μ.withDensity (g ∘ f)
  have hle' : ν≤μ := (withDensity_mono h1).trans_eq (by simp)
  have hv : ν.map f=τ := by
    rw [←Measure.withDensity_rnDeriv_eq τ ξ (Measure.absolutelyContinuous_of_le hle)]
    ext B hB
    rw [Measure.map_apply hf hB,withDensity_apply _ hB]
    change (μ.withDensity (g ∘ f)) (f ⁻¹' B)=∫⁻ z in B,g z ∂μ.map f
    rw [withDensity_apply _ (hf hB),setLIntegral_map hB hg hf]
    rfl
  refine ⟨ν,isFiniteMeasure_of_le μ hle',hle',hv,?_⟩
  rw [←hv]
  simp only [measureReal_def,Measure.map_apply hf MeasurableSet.univ,preimage_univ]
#print axioms lift
end ConditionalPowers.CodedSubmeasure
