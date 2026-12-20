import SliceOscillations.Orbit.GrowingWindows
import SliceOscillations.Spectrum.Loss

/-! The estimate covers all increments and centered covariances
measured on starting blocks within a fixed multiple of their length. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.MovingPairs

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution ContinuousWindows Pairs Averages.Maximal

def covariance (a : ℕ → ℝ) (s k : ℕ) := avg (fun i => centeredPair a k (i+s))

def energy (a : ℕ → ℝ) (s k n : ℕ) := avg (fun i => squaredGap a k (i+s)) n / 2

def lags (k : ℕ) (j : Fin 2) := if j = 0 then 0 else k

variable {v : Circle} {a : ℕ → ℝ}

theorem pairs (law : WindowLaw.Law v a) (h : GrowingWindows.Law v a)
    {φ : Test 2} (c : Continuous φ) {F : ℕ → ℕ → ℝ}
    (eq : ∀ k n, φ (Windows.read (lags k) (WindowLaw.directions v) a n) = F k n)
    {L : ℕ → ℝ} (known : ∀ k, Tendsto (avg (F k)) atTop (𝓝 (L k)))
    (A : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s k : ℕ, s+k ≤ A*n → |avg (fun i => F k (i+s)) n - L k| < ε := by
  have target (k : ℕ) : WindowLaw.joint (lags k) φ = L k := by
    have q := law 2 (lags k) φ c
    simp_rw [eq] at q
    exact tendsto_nhds_unique q (known k)
  filter_upwards [h 2 φ c A ε p] with n t s k b
  have valid (j : Fin 2) : s + lags k j ≤ A*n := by
    unfold lags
    split
    · omega
    exact b
  have y := t (lags k) s valid
  simp_rw [sample,eq,target] at y
  exact y

theorem covariances (law : WindowLaw.Law v a) (h : GrowingWindows.Law v a)
    (A : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s k : ℕ, s+k ≤ A*n → |covariance a s k n - Syndetic.lag k| < ε := by
  let φ := fun z : Circle × (Fin 2 → ℝ) =>
    (z.2 0 - sampleMean) * (z.2 1 - sampleMean)
  have eq (k n : ℕ) :
      φ (Windows.read (lags k) (WindowLaw.directions v) a n) = centeredPair a k n := by
    simp [φ,lags,Windows.read,centeredPair]
  exact pairs law h (by unfold φ; fun_prop : Continuous φ) eq (Pairs.covariances law) A p

theorem increments (law : WindowLaw.Law v a) (h : GrowingWindows.Law v a)
    (A : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s k : ℕ, s+k ≤ A*n →
      |energy a s k n - Spectrum.Loss.drop univ (k • Rotation.shift)| < ε := by
  let φ := fun z : Circle × (Fin 2 → ℝ) => (z.2 1 - z.2 0)^2
  have eq (k n : ℕ) :
      φ (Windows.read (lags k) (WindowLaw.directions v) a n) = squaredGap a k n := by
    simp [φ,lags,Windows.read,squaredGap]
  have t := pairs law h (by unfold φ; fun_prop : Continuous φ) eq (Pairs.increments law)
    A (by positivity : 0 < 2*ε)
  filter_upwards [t] with n u s k b
  have q := u s k b
  rw [energy,Spectrum.Loss.total]
  rw [Syndetic.lag,abs_lt] at q
  rw [abs_lt]
  constructor <;> linarith [q.1,q.2]

end SliceOscillations.Orbit.MovingPairs
