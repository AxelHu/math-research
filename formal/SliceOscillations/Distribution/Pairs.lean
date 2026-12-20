import SliceOscillations.Distribution.Process
import SliceOscillations.Distribution.LagRange

/-! Autocovariances and mean-square increments of the observed
counts are read directly from the two-coordinate window law. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Pairs

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open WindowLaw Correlation Syndetic Averages.Maximal

variable {v : Circle} {a : ℕ → ℝ}

def sampleMean := Angles.value id

def centeredPair (a : ℕ → ℝ) (k n : ℕ) :=
  (a n - sampleMean) * (a (n+k) - sampleMean)

def squaredGap (a : ℕ → ℝ) (k n : ℕ) := (a (n+k) - a n)^2

theorem covariances (h : WindowLaw.Law v a) (k : ℕ) :
    Tendsto (avg (centeredPair a k)) atTop (𝓝 (lag k)) := by
  let l := fun i : Fin 2 => if i = 0 then 0 else k
  let φ := fun z : Circle × (Fin 2 → ℝ) =>
    (z.2 0 - sampleMean) * (z.2 1 - sampleMean)
  have c : Continuous φ := by unfold φ; fun_prop
  have f : (fun n => φ (Windows.read l (directions v) a n)) = centeredPair a k := by
    funext n
    simp [φ,Windows.read,l,centeredPair]
  have g : joint l φ = lag k := by
    unfold joint lag cov
    apply congrArg (ErgodicMean.mean (volume : Measure Torus))
    funext x
    simp [φ,l,centered,Angles.phase,sampleMean,Rotation.step,spin]
  rw [← f,← g]
  exact h 2 l φ c

theorem increments (h : WindowLaw.Law v a) (k : ℕ) :
    Tendsto (avg (squaredGap a k)) atTop (𝓝 (2 * (cov 0 - lag k))) := by
  have z := covariances h 0
  rw [show lag 0 = cov 0 by rw [lag,zero_smul]] at z
  have t := (Shift.iff (centeredPair a 0) k (cov 0)).mpr z
  have l := (z.add t).sub ((covariances h k).const_mul 2)
  rw [show cov 0 + cov 0 - 2 * lag k = 2 * (cov 0 - lag k) by ring] at l
  refine l.congr' (Eventually.of_forall fun n => ?_)
  change avg (centeredPair a 0) n + avg (fun i => centeredPair a 0 (i+k)) n -
    2 * avg (centeredPair a k) n = _
  unfold avg
  rw [mul_left_comm (2:ℝ),← mul_add,← mul_sub,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply congrArg ((n:ℝ)⁻¹ * ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [centeredPair,squaredGap,Nat.add_zero]
  ring

theorem nearly_repeats (h : WindowLaw.Law v a) {ε : ℝ} (p : 0 < ε) :
    BoundedGaps (fun k => ∃ r : ℝ, r < ε ∧ Tendsto (avg (squaredGap a k)) atTop (𝓝 r)) := by
  obtain ⟨M,hM⟩ := peaks (sub_lt_self (cov 0) (half_pos p))
  refine ⟨M,fun m => ?_⟩
  obtain ⟨k,u,b,hk⟩ := hM m
  exact ⟨k,u,b,_,by linarith,increments h k⟩

end SliceOscillations.Distribution.Pairs
