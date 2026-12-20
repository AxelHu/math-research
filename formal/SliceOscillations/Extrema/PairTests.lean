import SliceOscillations.Extrema.Range

/-! For a pair of lags the two endpoint laws determine both the
centered covariance and the mean-square increment. At the zero record
the centered product equals the square of the global mean. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.PairTests

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Orbit.ContinuousWindows Averages.Maximal

def cov : Test 2 := fun z => (z.2 0 - Pairs.sampleMean) * (z.2 1 - Pairs.sampleMean)

def square : Test 2 := fun z => (z.2 1 - z.2 0)^2

def both (i : Fin 2) := if i = 0 then cov else square

theorem cov_cont : Continuous cov := by unfold cov; fun_prop

theorem square_cont : Continuous square := by unfold square; fun_prop

theorem continuous (i : Fin 2) : Continuous (both i) := by
  unfold both
  split
  · exact cov_cont
  exact square_cont

theorem zero_cov : Lower.flat cov = Pairs.sampleMean^2 := by
  simp only [Lower.flat,ErgodicMean.mean,cov,Pi.zero_apply,zero_sub,neg_mul_neg,
    integral_const,smul_eq_mul]
  rw [mul_comm,mul_div_cancel_right₀ _ measureReal_univ_ne_zero,pow_two]

theorem zero_square : Lower.flat square = 0 := by
  simp [Lower.flat,ErgodicMean.mean,square]

theorem pair (v : Circle) (a : ℕ → ℝ) (k i : ℕ) :
    cov (Windows.read (MovingPairs.lags k) (WindowLaw.directions v) a i) = Pairs.centeredPair a k i := by
  simp [cov,Windows.read,MovingPairs.lags,Pairs.centeredPair]

theorem difference (v : Circle) (a : ℕ → ℝ) (k i : ℕ) :
    square (Windows.read (MovingPairs.lags k) (WindowLaw.directions v) a i) = Pairs.squaredGap a k i := by
  simp [square,Windows.read,MovingPairs.lags,Pairs.squaredGap]

theorem cov_target {v : Circle} {a : ℕ → ℝ} (law : WindowLaw.Law v a) (k : ℕ) :
    WindowLaw.joint (MovingPairs.lags k) cov = Syndetic.lag k := by
  have h := law _ (MovingPairs.lags k) cov cov_cont
  simp_rw [pair] at h
  exact tendsto_nhds_unique h (Pairs.covariances law k)

theorem square_target {v : Circle} {a : ℕ → ℝ} (law : WindowLaw.Law v a) (k : ℕ) :
    WindowLaw.joint (MovingPairs.lags k) square =
      2 * (Correlation.cov 0 - Syndetic.lag k) := by
  have h := law _ (MovingPairs.lags k) square square_cont
  simp_rw [difference] at h
  exact tendsto_nhds_unique h (Pairs.increments law k)

theorem observed_cov (v : Circle) (a : ℕ → ℝ) (k s n : ℕ) :
    sample v a cov (MovingPairs.lags k) s n = MovingPairs.covariance a s k n := by
  simp only [sample,pair,MovingPairs.covariance]

theorem observed_square (v : Circle) (a : ℕ → ℝ) (k s n : ℕ) :
    sample v a square (MovingPairs.lags k) s n = avg (fun i => Pairs.squaredGap a k (i+s)) n := by
  simp only [sample,difference]

end SliceOscillations.Extrema.PairTests
