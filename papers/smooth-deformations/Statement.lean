import SmoothDeformations
import Mathlib.Tactic.Ring

/-! Lemma 5.1 at one target, with Jacobian bound B / t^q, and total
threshold budget number of cells times a at most D. -/

namespace SmoothDeformationsStatements

open MeasureTheory SmoothDeformations

variable {X U Y Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace U] [MeasurableSpace Y] [MetricSpace X] [MetricSpace U]
  [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

example
    (μ : Measure X) [IsFiniteMeasure μ] (P : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] (cells : Finset ι) (C : ι → Set X)
    (T : ι → Ω → Trial X U Y) (y : Y)
    (q : ℕ) (B t a D : ℝ) (hB : 0 ≤ B) (ht : 0 < t) (ha : 0 ≤ a)
    (hbudget : cells.card * a ≤ D)
    (hC : ∀ i ∈ cells, MeasurableSet (C i))
    (hR : ∀ i ∈ cells, ∀ ω, (T i ω).Regular)
    (H : ∀ i ∈ cells, ∀ ω, (T i ω).Geometry (C i) y (B / t ^ q) a)
    (hmeas : ∀ i ∈ cells, Measurable (fun ω =>
      ∫ z in C i, (T i ω).charge μ (C i) z ∂μ)) :
    (∑ i ∈ cells, ∫ ω, ∫ z in C i, (T i ω).charge μ (C i) z ∂μ ∂P i)
      ≤ 2 * (B / t ^ q) * D := by
  apply (light_cell_estimate μ P cells C T y (B / t ^ q) a
    (by positivity) ha hC hR H hmeas).trans
  calc
    _ = 2 * (B / t ^ q) * (cells.card * a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)

end SmoothDeformationsStatements
