import CutOverlaps.PacketGainBlLog

/-! If the function is zero-free, its logarithmic deficit is
a nonnegative harmonic function. Its value at any given witness
controls that deficit and its oscillation on the inner disk. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}

variable {x : ℂ} {ε : ℝ} {k : ℕ}

def deficit (A : ℝ) (f : ℂ → ℂ) (z : ℂ) := Real.log A - Real.log ‖f z‖

def price (r ε : ℝ) := 5*Real.log 2 + (Real.log (10*r) - Real.log ε)

def speed (r ε : ℝ) := 10*Real.log 2/r + 1/ε

def Safe (Z : Finset ℂ) (c : ℂ) (r ε : ℝ) (z : ℂ) :=
  dist z c ≤ r ∧ ∀ x ∈ Z, ε ≤ dist z x

structure Local (f : ℂ → ℂ) (c : ℂ) (r A ε : ℝ) (k : ℕ) (Z : Finset ℂ) : Prop where
  size : Z.card ≤ k
  live : ∀ z, Safe Z c r ε z → 0 < ‖f z‖
  cost : ∀ z, Safe Z c r ε z → deficit A f z ≤ k*price r ε
  oscillation : ∀ y z, Safe Z c r ε y → Safe Z c r ε z →
    Real.log ‖f y‖ - Real.log ‖f z‖ ≤ k*speed r ε * dist y z


theorem Bounded.zero_free (hf : Bounded f c r A)
    (hr : 0 < r) (ha : 0 < A) (pos : 0 < ε) (small : ε ≤ r)
    (hw : dist w c ≤ r) (anchor : A < 2^k * ‖f w‖)
    (free : ∀ z, dist z c ≤ 4*r → f z ≠ 0) :
    Local f c r A ε k ∅ := by
  have harmonic : HarmonicOnNhd (deficit A f) (closedBall c (4*r)) := by
    intro z hz
    rw [mem_closedBall] at hz
    have inner : closedBall c (16*r) ∈ nhds z :=
      closedBall_mem_nhds_of_mem (mem_ball.mpr (by linarith only [hz,hr]))
    have smooth := hf.smooth.analyticAt inner
    exact (harmonicAt_const (Real.log A)).sub (smooth.harmonicAt_log_norm (free z hz))
  have nn (z) (hz : z ∈ closedBall c (4*r)) : 0 ≤ deficit A f z := by
    rw [mem_closedBall] at hz
    exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (free z hz))
      (hf.bound z (mem_closedBall.mpr (by linarith only [hz,hr]))))
  have witness : deficit A f w ≤ k*Real.log 2 := by
    have low := Real.log_le_log ha anchor.le
    rw [Real.log_mul (by positivity)
      (norm_ne_zero_iff.mpr (free w (by linarith only [hw,hr]))),Real.log_pow] at low
    unfold deficit
    linarith only [low]
  obtain ⟨low,high⟩ := stable hr harmonic nn hw witness
  refine ⟨by simp,fun z hz => norm_pos_iff.mpr (free z (by linarith only [hz.1,hr])),?_,?_⟩
  · intro z hz
    have e : 0 ≤ Real.log (10*r) - Real.log ε :=
      sub_nonneg.mpr (Real.log_le_log pos (by linarith only [small,hr]))
    refine (low z hz.1).trans ?_
    unfold price
    linarith only [mul_nonneg (Nat.cast_nonneg k) e]
  intro y z hy hz
  have d := (abs_le.mp (high y z hy.1 hz.1)).1
  unfold deficit at d
  have le : Real.log ‖f y‖ - Real.log ‖f z‖ ≤
      10*((k:ℝ)*Real.log 2)/r * dist y z := by linarith only [d]
  refine le.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  unfold speed
  rw [mul_add]
  exact le_add_of_le_of_nonneg (by exact le_of_eq (by ring)) (by positivity)

end DistinctPressure.PacketGain.Localization
