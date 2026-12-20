import SliceOscillations.Transfer.Period
import SliceOscillations.Transfer.Graph

/-! Absolute Cesàro convergence for the true (zero tolerance) hit counts.
This applies to Lebesgue-typical offsets on the entire line. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Hits

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Graph Averages.Maximal

theorem torus : ∀ᵐ x : Torus ∂volume, ∀ᵐ y ∂volume,
    Tendsto (avg (Graph.error (e x) y)) atTop (𝓝 0) := by
  filter_upwards [Period.angles Graph.compact] with x hx
  filter_upwards [hx] with y hy
  rwa [Graph.average] at hy

theorem scalar : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume,
    Tendsto (avg (Graph.error (Circle.exp θ) y)) atTop (𝓝 0) := by
  filter_upwards [Rotation.lift (fun x => ∀ᵐ y ∂volume,
    Tendsto (avg (Graph.error (e x) y)) atTop (𝓝 0)) torus] with θ h
  rwa [Reflection.coe] at h

theorem actual : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume,
    Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * ∑ n ∈ Finset.range m,
      |(125/169:ℝ)^n * GPBranchCount.count (Circle.exp θ) y univ n -
        ((sigma (Circle.exp θ)).rnDeriv volume y).toReal *
          volume.real (N (Circle.exp θ * spin n))|) atTop (𝓝 0) :=
  scalar

end SliceOscillations.Transfer.Hits
