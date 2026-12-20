import MobiusOverlaps.BorelGrid

/-! The comparison for any actual Borel probability measure
concentrated on the compact invariant set. No stationarity,
independence or coding-space model is assumed. -/

noncomputable section
open MeasureTheory Real
namespace MobiusOverlaps.Example

variable (μ : Measure Space) [IsProbabilityMeasure μ]

def upperInformation := upperRate fun k =>
  ∑ i ∈ charged μ k, Small.info (tileMass μ k i)

def upperRenyi (r : ℝ) := upperRate fun k =>
  log (∑ i ∈ charged μ k, tileMass μ k i ^ r) / (1-r)

theorem measure_information (hμ : ∀ᵐ z ∂μ, z ∈ compactSet) :
    upperInformation μ ≤ log 2 / log 9 :=
  shannon_upper (fromMeasure μ hμ)

theorem measure_renyi (hμ : ∀ᵐ z ∂μ, z ∈ compactSet) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    upperRenyi μ r ≤ log 2 / log 9 :=
  renyi_upper (fromMeasure μ hμ) hr hr'

theorem measure_gap (hμ : ∀ᵐ z ∂μ, z ∈ compactSet) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ s t, UniqueRoot (intrinsicSum r) s ∧ UniqueRoot (fullSum r) t ∧
      s < min 1 t ∧ upperRenyi μ r < min 1 t :=
  true_vs_full (fromMeasure μ hμ) hr hr'

theorem measure_shannon_gap (hμ : ∀ᵐ z ∂μ, z ∈ compactSet)
    {χ : ℝ} (lo : bits 9 ≤ χ) (hi : χ ≤ bits 25) :
    upperInformation μ < min 1 (2/χ) :=
  (measure_information μ hμ).trans_lt (exponent_gap.trans_le (entropy_quotient_gap lo hi).2.2)

end MobiusOverlaps.Example
