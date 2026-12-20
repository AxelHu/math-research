import SliceOscillations.Orbit.BlockEstimate

/-! A single typical observed slice admits the growing window law,
all moving energy estimates, and singular lower bounds on arbitrary long lag blocks. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Spectrum MovingPairs BlockEstimate

structure Record (v : Circle) (a : ℕ → ℝ) : Prop where
  fixed : WindowLaw.Law v a
  growing : GrowingWindows.Law v a
  covariance : ∀ (A : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    ∀ s k : ℕ, s+k ≤ A*n → |MovingPairs.covariance a s k n - Syndetic.lag k| < ε
  energy : ∀ (A : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    ∀ s k : ℕ, s+k ≤ A*n → |MovingPairs.energy a s k n - Loss.drop univ (k • Rotation.shift)| < ε
  blocks : ∀ V ∈ 𝓝 (0:Torus), ∀ (A : ℕ) (K : ℝ),
    ∃ N M : ℕ, ∀ n ≥ N, ∀ m ≥ M, ∀ s r : ℕ, s+r+m ≤ A*n →
      K < statistic a V n s r m
  initial : ∀ V ∈ 𝓝 (0:Torus), Tendsto (fun n => statistic a V n 0 0 n) atTop atTop

theorem from_joint {a : ℕ → ℝ} {v : Circle} {M : ℝ} (h : ∀ n, a n ∈ Icc 0 M)
    (law : WindowLaw.Law v a) : Record v a := by
  have u := GrowingWindows.from_joint h law
  exact ⟨law,u,fun A _ => MovingPairs.covariances law u A,
    fun A _ => MovingPairs.increments law u A,fun _ p => BlockEstimate.divergence law u p,
    fun _ => BlockEstimate.initial law u⟩

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    0 < Averages.Offsets.density (Circle.exp θ) y ∧
      Record (Circle.exp θ) (CountLaw.sample (Circle.exp θ) y) := by
  filter_upwards [Process.all,Transfer.Period.all] with θ law bound
  filter_upwards [law,ae_restrict_of_ae bound] with y v b
  obtain ⟨_,u,_⟩ := CountLaw.bounded v.1 b
  exact ⟨v.1,from_joint u v.2⟩

end SliceOscillations.Orbit.Main
