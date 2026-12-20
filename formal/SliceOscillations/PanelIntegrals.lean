import SliceOscillations.RepresentativeCells

/-! Integrating the functions constant on one level of cylinders
computes the weighted conditional cell masses. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.PanelIntegrals

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open RepresentativeCells

variable {v : Circle} {y : ℝ} {k : ℕ}

theorem integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (b : Word k → ℝ) :
    Integrable (panelValue b) μ := by
  unfold panelValue
  exact integrable_finset_sum _ (fun w _ =>
    (integrable_const (b w)).indicator (GPConditionalSupport.compact w).measurableSet)

theorem integral_formula (μ : Measure ℂ) [IsFiniteMeasure μ] (b : Word k → ℝ) :
    ∫ z, panelValue b z ∂μ = ∑ w, (μ (cell w)).toReal * b w := by
  unfold panelValue
  rw [integral_finset_sum _ (fun w _ =>
    (integrable_const (b w)).indicator (GPConditionalSupport.compact w).measurableSet)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_indicator (GPConditionalSupport.compact w).measurableSet,
    setIntegral_const,measureReal_def,smul_eq_mul]

theorem all_cells (hs : (κ v y).support = slice v y) (k : ℕ) :
    ∑ w : Word k, (κ v y (cell w)).toReal = 1 := by
  have eq : panelValue (fun _ : Word k => (1:ℝ)) =ᵐ[κ v y] fun _ => 1 := by
    filter_upwards [Measure.support_mem_ae (μ := κ v y)] with z hz
    rw [hs] at hz
    obtain ⟨w,hw⟩ := covers k hz.1
    exact value_of_mem hw _
  have h := integral_congr_ae eq
  rw [integral_formula,integral_const] at h
  simpa only [mul_one,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using h

theorem integrable_test (hs : (κ v y).support = slice v y)
    {φ : ℂ → ℝ} (hf : Test (slice v y) φ) : Integrable φ (κ v y) := by
  refine (integrable_const (1:ℝ)).mono' hf.measurable.aestronglyMeasurable ?_
  have carried : ∀ᵐ z ∂κ v y, z ∈ slice v y := by
    rw [← hs]
    exact Measure.support_mem_ae
  filter_upwards [carried] with z hz
  rw [Real.norm_eq_abs]
  exact hf.bounded z hz

theorem error (hs : (κ v y).support = slice v y)
    {φ : ℂ → ℝ} (fint : Integrable φ (κ v y))
    (b : Word k → ℝ) {δ : ℝ} (close : ∀ z ∈ slice v y, |φ z - panelValue b z| ≤ δ) :
    |(∫ z, φ z ∂κ v y) - ∑ w, (κ v y (cell w)).toReal * b w| ≤ δ := by
  have carried : ∀ᵐ z ∂κ v y, z ∈ slice v y := by
    rw [← hs]
    exact Measure.support_mem_ae
  have h : ∀ᵐ z ∂κ v y, ‖φ z - panelValue b z‖ ≤ δ := by
    filter_upwards [carried] with z hz
    rw [Real.norm_eq_abs]
    exact close z hz
  rw [← integral_formula,← integral_sub fint (integrable _ b),← Real.norm_eq_abs]
  simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
    norm_integral_le_of_norm_le_const h

end SliceOscillations.PanelIntegrals
