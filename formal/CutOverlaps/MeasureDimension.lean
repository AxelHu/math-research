import CutOverlaps.DimensionSupport

/-! Both Hausdorff dimensions of the measure and an attaining
Borel set. The infima are explicitly over Borel sets, while
the lower bound holds even for arbitrary sets of positive
outer measure. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CutOverlaps.Ball

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)

def lowerDimension : ℝ≥0∞ :=
  ⨅ E : Set X, ⨅ (_ : MeasurableSet E), ⨅ (_ : μ E ≠ 0), dimH E

def upperDimension : ℝ≥0∞ :=
  ⨅ E : Set X, ⨅ (_ : MeasurableSet E), ⨅ (_ : μ Eᶜ = 0), dimH E

structure Hausdorff (D : ℝ) : Prop where
  pointwise : Exact μ D
  positive : ∀ E : Set X, μ E ≠ 0 → ENNReal.ofReal D ≤ dimH E
  full : ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ = 0 ∧ dimH E = ENNReal.ofReal D
  lower : lowerDimension μ = ENNReal.ofReal D
  upper : upperDimension μ = ENNReal.ofReal D

variable [IsProbabilityMeasure μ]

omit [MetricSpace X] in
theorem full_nonzero {E : Set X} (all : μ Eᶜ = 0) : μ E ≠ 0 := by
  intro zero
  have contra := measure_union_null zero all
  rw [union_compl_self,measure_univ] at contra
  exact one_ne_zero contra

theorem lower_le_upper : lowerDimension μ ≤ upperDimension μ := by
  exact le_iInf fun E => le_iInf fun meas => le_iInf fun all =>
    iInf_le_of_le E (iInf_le_of_le meas (iInf_le_of_le (full_nonzero μ all) le_rfl))

variable [BorelSpace X] [SecondCountableTopology X]

theorem hausdorff {D : ℝ} (d : 0 ≤ D) (typical : ∀ᵐ x ∂μ, Dyadic μ D x) :
    Hausdorff μ D := by
  obtain ⟨E,mE,full,dim⟩ := support_dimension typical
  have above : upperDimension μ ≤ ENNReal.ofReal D :=
    iInf_le_of_le E (iInf_le_of_le mE (iInf_le_of_le full dim.le))
  have below : ENNReal.ofReal D ≤ lowerDimension μ :=
    le_iInf fun _ => le_iInf fun _ => le_iInf fun live => dimension_lower typical live
  exact ⟨exact_of_dyadic μ _ d typical,fun _ => dimension_lower typical,⟨E,mE,full,dim⟩,
    le_antisymm ((lower_le_upper μ).trans above) below,
    le_antisymm above (below.trans (lower_le_upper μ))⟩

end CutOverlaps.Ball
