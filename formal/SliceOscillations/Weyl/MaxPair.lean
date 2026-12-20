import SliceOscillations.Weyl.Differences

/-! For moving lags a monotone majorant still applies. In return phases
its graph mean is close to the second moment of the angular length. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.MaxPair

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Paths Tracks Orbit.ContinuousWindows Extrema

def test : Test 2 := fun z => (max (z.2 0) (z.2 1)) ^ 2

def square (p : Space) := (p.2 0)^2

def moment := Radial.angular square

def population (k : ℕ) := WindowLaw.joint (Orbit.MovingPairs.lags k) test

theorem continuous : Continuous test := by unfold test; fun_prop

theorem increasing : TestBounds.Increasing test := by
  intro _ x y a b
  exact pow_le_pow_left₀ ((a 0).trans (le_max_left _ _)) (max_le_max (b 0) (b 1)) _

theorem point {u v : ℝ} (a : u ∈ Icc (0:ℝ) 25) (b : v ∈ Icc (0:ℝ) 25)
    {δ : ℝ} (t : 0 < δ) :
    (max u v)^2 ≤ u^2 + δ + (625 / δ) * (v-u)^2 := by
  have nn : 0 ≤ (625 / δ) * (v-u)^2 := by positivity
  rcases le_total v u with h|h
  · rw [max_eq_left h]
    linarith
  rw [max_eq_right h]
  have i : v^2-u^2 ≤ 50*(v-u) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (add_le_add a.2 b.2))]
  have j : 50*(v-u) ≤ δ + (625 / δ) * (v-u)^2 := by
    field_simp
    nlinarith [sq_nonneg (δ - 25*(v-u))]
  linarith

theorem profile (k : ℕ) :
    population k = ∫ z, (max (Angles.phase z) (Angles.phase (turn k z)))^2 ∂Stationary.base := by
  rw [population,WindowLaw.joint,Stationary.mean]
  apply congrArg (ErgodicMean.mean (volume : Measure Torus))
  funext z
  simp [test,Angles.phase,turn,Rotation.step,Orbit.MovingPairs.lags,spin]

theorem majorizes {a : ℕ → ℝ} (h : ∀ i, 0 ≤ a i) (v : Circle) (k s n : ℕ) :
    Differences.gap a k s n ≤
      sample v a test (Orbit.MovingPairs.lags k) s n := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (n:ℝ)⁻¹)
  apply Finset.sum_le_sum
  intro i _
  simp only [test,Distribution.Windows.read,Orbit.MovingPairs.lags,if_true,
    Pairs.squaredGap,Nat.add_zero]
  have b : |a (i+s+k) - a (i+s)| ≤ max (a (i+s)) (a (i+s+k)) := by
    rw [abs_le]
    constructor <;> linarith [h (i+s),h (i+s+k),le_max_left (a (i+s)) (a (i+s+k)),
      le_max_right (a (i+s)) (a (i+s+k))]
  simpa using (pow_le_pow_left₀ (abs_nonneg _) b 2)

end SliceOscillations.Weyl.MaxPair
