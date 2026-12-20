import SliceOscillations.Weyl.Radial
import SliceOscillations.Weyl.Envelope

/-! The square of a fixed-lag difference is radial despite failing
coordinatewise monotonicity. Its upper Weyl mean equals the angular variance of that difference. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Differences

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Scalars Proportions Distribution

def test (k : ℕ) (p : Space) := (p.2 k - p.2 0)^2

def cost (k : ℕ) := 2 * (Correlation.cov 0 - Syndetic.lag k)

def gap (a : ℕ → ℝ) (k s n : ℕ) := Extrema.BlockMath.block (Pairs.squaredGap a k) s n

theorem continuous (k : ℕ) : Continuous (test k) := by unfold test; fun_prop

theorem between (k : ℕ) : Radial.Between (test k) := by
  intro z c h
  have r : test k (draw c z) = c^2 * test k (Tracks.graph z) := by
    simp only [test,draw,Tracks.graph,← mul_sub,mul_pow]
  have nn : 0 ≤ test k (Tracks.graph z) := sq_nonneg _
  have b : test k (Tracks.zero z) = 0 := by simp [test,Tracks.zero]
  rw [r,b]
  exact ⟨by positivity,mul_le_of_le_one_left nn (pow_le_one₀ h.1 h.2)⟩

theorem sequence (p : Space) (k : ℕ) :
    Weyl.Windows.sequence p (test k) = Pairs.squaredGap p.2 k := by
  funext n
  simp only [Weyl.Windows.sequence,move,test,Pairs.squaredGap,Nat.add_zero]

variable {x : Torus} {y : ℝ}

theorem angular (h : Paths.Main.Good x y) (k : ℕ) :
    Radial.angular (test k) = cost k := by
  rw [cost,← Extrema.PairTests.square_target h.2 k,Radial.angular,Stationary.mean]
  apply congrArg (ErgodicMean.mean (volume : Measure Torus))
  funext z
  simp [test,Tracks.graph,turn,Angles.phase,Rotation.step,Extrema.PairTests.square,
    Orbit.MovingPairs.lags,spin]

theorem exact (h : Paths.Main.Good x y) (k : ℕ) :
    Exact.Range (Optimal.start x y) (test k) 0 (cost k) := by
  have z : Radial.floorValue (test k) = 0 := by simp [Radial.floorValue,test,Tracks.zero]
  rw [← z,← angular h k]
  exact Radial.all h (continuous k) (between k)

theorem upper (h : Paths.Main.Good x y) (k : ℕ) (L : ℕ → ℕ) :
    Tendsto (fun n => sSup ((fun s => gap (CountLaw.sample (e x) y) k s n) '' Ici (L n)))
      atTop (𝓝 (cost k)) := by
  have u := Envelope.upper (Differences.exact h k) L
  rw [sequence] at u
  exact u

theorem positive {k : ℕ} (h : 0 < k) : 0 < cost k :=
  mul_pos (by norm_num) (sub_pos.mpr ((le_abs_self _).trans_lt (Rigidity.strict h)))

theorem many {ε : ℝ} (a : 0 < ε) : Syndetic.BoundedGaps (fun k => cost k < ε) := by
  obtain ⟨M,h⟩ := Syndetic.peaks (sub_lt_self (Correlation.cov 0) (half_pos a))
  refine ⟨M,fun j => ?_⟩
  obtain ⟨k,u,v,w⟩ := h j
  exact ⟨k,u,v,by unfold cost; linarith⟩

end SliceOscillations.Weyl.Differences
