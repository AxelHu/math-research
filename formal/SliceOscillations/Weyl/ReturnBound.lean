import SliceOscillations.Weyl.Moments

/-! A return radius works at every sufficiently long window, uniformly
in the start and in the lag. The angular increment controls the radius. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.ReturnBound

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Distribution

theorem small {ε : ℝ} (a : 0 < ε) :
    ∃ δ > 0, ∀ k : ℕ, dist (k • Rotation.shift) 0 < δ → Differences.cost k < ε := by
  obtain ⟨δ,d,w⟩ := Metric.continuousAt_iff.mp
    (Correlation.continuous.continuousAt (x := 0)) (ε/2) (half_pos a)
  refine ⟨δ,d,fun k h => ?_⟩
  have b := w h
  rw [Real.dist_eq,abs_lt] at b
  unfold Differences.cost Syndetic.lag
  linarith [b.1]

theorem near {x : Torus} {y : ℝ} (h : Paths.Main.Good x y) {ε : ℝ} (a : 0 < ε) :
    ∃ δ > 0, ∀ k : ℕ, dist (k • Rotation.shift) 0 < δ →
      MaxPair.population k < MaxPair.moment + ε := by
  have e := half_pos a
  obtain ⟨δ,d,b⟩ := small (div_pos e (show 0 < 625 / (ε/2) by positivity))
  refine ⟨δ,d,fun k q => ?_⟩
  have u := (lt_div_iff₀ (show 0 < 625 / (ε/2) by positivity)).mp (b k q)
  linarith [Moments.estimate h k e]

theorem uniform {x : Torus} {y : ℝ} (h : Paths.Main.Good x y) {ε : ℝ} (a : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ s k : ℕ, dist (k • Rotation.shift) 0 < δ →
      Differences.gap (CountLaw.sample (e x) y) k s n < MaxPair.moment + ε := by
  obtain ⟨δ,d,b⟩ := near h (half_pos a)
  obtain ⟨_,m,_⟩ := CountLaw.bounded h.1.1 h.1.2
  refine ⟨δ,d,?_⟩
  filter_upwards [Extrema.Upper.all h.1 h.2 MaxPair.continuous MaxPair.increasing (half_pos a)]
    with n g s k q
  refine (MaxPair.majorizes (fun i => (m i).1) (e x) k s n).trans_lt ?_
  refine (g (Orbit.MovingPairs.lags k) s).trans ?_
  change MaxPair.population k + ε/2 < _
  linarith [b k q]

end SliceOscillations.Weyl.ReturnBound
