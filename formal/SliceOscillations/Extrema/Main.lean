import SliceOscillations.Extrema.HighRange
import SliceOscillations.Extrema.PairReadout
import SliceOscillations.Extrema.Single

/-! One full set of actual observations supports every test, tuple
of lags and phase selected in the unrestricted block laws. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows Visits.LocalControl TestBounds

def total (a : ℕ → ℝ) {d : ℕ} (l : Fin d → ℕ) (s n : ℕ) :=
  ∑ j, BlockMath.block a (s+l j) n

theorem deficit {d : ℕ} {v : Circle} {y : ℝ} (adm : Admissible v y)
    (law : Orbit.Main.Record v (CountLaw.sample v y)) {φ : Test d} (c : Continuous φ)
    {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      |sample v (CountLaw.sample v y) φ l s n - WindowLaw.joint l φ| <
        ε + C * ((d:ℝ) * Angles.value id - total (CountLaw.sample v y) l s n) ∧
      |sample v (CountLaw.sample v y) φ l s n - Lower.flat φ| <
        ε + C * total (CountLaw.sample v y) l s n := by
  simpa only [Defect.gap,SumTest.predicted,SumTest.observed,total] using
    Rigidity.quantitative adm law.fixed c p

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let v := Circle.exp θ
    let a := CountLaw.sample v y
    Admissible v y ∧ Orbit.Main.Record v a ∧
      (∀ (d : ℕ) (φ : Test d), Continuous φ → Increasing φ → Range.Limit v a φ) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ), (∀ j, Ramp.regular (t j)) → (∃ j, 0 < t j) →
        HighRange.Limit v a t) := by
  filter_upwards [Visits.Main.all] with θ h
  exact h.mono fun _ a => ⟨a.1,a.2,fun _ _ => Range.all a.1 a.2,fun _ _ => HighRange.all a.1 a.2⟩

end SliceOscillations.Extrema.Main
