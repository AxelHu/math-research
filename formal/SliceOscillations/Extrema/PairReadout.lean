import SliceOscillations.Extrema.PairTests
import SliceOscillations.Extrema.Simultaneous

/-! Two arbitrarily late starts realize the angular covariance and
increment pair and the corresponding zero-record pair for every lag,
uniformly in the choice of the lag. The two tests share each start. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.PairReadout

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Orbit.ContinuousWindows Visits.LocalControl
open Averages.Maximal

variable {v : Circle} {y : ℝ}

def Joint (a : ℕ → ℝ) (k s n : ℕ) (c g ε : ℝ) : Prop :=
  |MovingPairs.covariance a s k n - c| < ε ∧
    |avg (fun i => Pairs.squaredGap a k (i+s)) n - g| < ε

theorem all (adm : Admissible v y) (law : Orbit.Main.Record v (CountLaw.sample v y))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k L : ℕ,
      (∃ s ≥ L, Joint (CountLaw.sample v y) k s n (Syndetic.lag k)
        (2 * (Correlation.cov 0 - Syndetic.lag k)) ε) ∧
      (∃ s ≥ L, Joint (CountLaw.sample v y) k s n (Pairs.sampleMean^2) 0 ε) := by
  filter_upwards [Simultaneous.all adm law PairTests.both PairTests.continuous p] with n h k L
  obtain ⟨⟨s,a,q⟩,⟨r,b,u⟩⟩ := h (MovingPairs.lags k) L
  refine ⟨⟨s,a,?_,?_⟩,⟨r,b,?_,?_⟩⟩
  · simpa [PairTests.both,PairTests.observed_cov,PairTests.cov_target law.fixed] using q 0
  · simpa [PairTests.both,PairTests.observed_square,PairTests.square_target law.fixed] using q 1
  · simpa [PairTests.both,PairTests.observed_cov,PairTests.zero_cov] using u 0
  simpa [PairTests.both,PairTests.observed_square,PairTests.zero_square] using u 1

end SliceOscillations.Extrema.PairReadout
