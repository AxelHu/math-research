import SliceOscillations.Transfer

/-! Independent reader statements. Every real-angle claim is with
respect to Lebesgue measure. The signed mark may be any integrable
representative fixed before selecting the exceptional set. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Statement

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Averages.Offsets

theorem all_directions : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume, ∀ l u : ℝ, l ≤ u →
    Tendsto (interval (Circle.exp θ) y l u) atTop
      (𝓝 ((u-l) * ((sigma (Circle.exp θ)).rnDeriv volume y).toReal)) :=
  Period.all

theorem actual : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume,
    Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * ∑ n ∈ Finset.range m,
      |(125/169:ℝ)^n * GPBranchCount.count (Circle.exp θ) y univ n -
        ((sigma (Circle.exp θ)).rnDeriv volume y).toReal *
          volume.real (N (Circle.exp θ * spin n))|) atTop (𝓝 0) :=
  Hits.scalar

theorem marked (g : Torus × ℝ → ℝ)
    (i : Integrable g ((volume : Measure Torus).prod volume)) :
    ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume, Tendsto (fun m : ℕ =>
      (m:ℝ)⁻¹ * ∑ n ∈ Finset.range m,
        |(125/169:ℝ)^n * (∑ w : Word n,
          g ((θ:Torus) + n • Rotation.shift,Averages.OffsetCount.address (Circle.exp θ) y w)) -
          ((sigma (Circle.exp θ)).rnDeriv volume y).toReal *
            ∫ t : ℝ, g ((θ:Torus) + n • Rotation.shift,t) ∂volume|) atTop (𝓝 0) :=
  Main.marked i

theorem line (g : ℝ → ℝ) (i : Integrable g volume) :
    ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume, Tendsto (fun m : ℕ =>
      (m:ℝ)⁻¹ * ∑ n ∈ Finset.range m,
        |(125/169:ℝ)^n * (∑ w : Word n, g (Averages.OffsetCount.address (Circle.exp θ) y w)) -
          ((sigma (Circle.exp θ)).rnDeriv volume y).toReal * ∫ t : ℝ, g t ∂volume|)
      atTop (𝓝 0) :=
  Main.on_line i

theorem windows (A : Set (Torus × ℝ)) (m : MeasurableSet A)
    (f : ((volume : Measure Torus).prod volume) A ≠ ∞) :
    ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume, Tendsto (fun k : ℕ =>
      (k:ℝ)⁻¹ * ∑ n ∈ Finset.range k,
        |(125/169:ℝ)^n * (∑ w : Word n, A.indicator (fun _ => (1:ℝ))
            ((θ:Torus) + n • Rotation.shift,Averages.OffsetCount.address (Circle.exp θ) y w)) -
          ((sigma (Circle.exp θ)).rnDeriv volume y).toReal *
            volume.real (Prod.mk ((θ:Torus) + n • Rotation.shift) ⁻¹' A)|)
        atTop (𝓝 0) :=
  Main.windows m f

#print axioms all_directions
#print axioms actual
#print axioms marked
#print axioms line
#print axioms windows

end SliceOscillations.Transfer.Statement
