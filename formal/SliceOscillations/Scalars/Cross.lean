import SliceOscillations.Scalars.Approximation
import SliceOscillations.Scalars.Flatten

/-! Consecutive or distant coordinates are compared without selecting
any of the lifted measures measurably. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Cross

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Distribution Residual Densities Distance Kernels

def cross (k : ℕ) (p : Space) :=
  |p.2 0 * Angles.phase (turn k p.1) - p.2 k * Angles.phase p.1|

def error (k j : ℕ) (x : Torus) := 25 * (tail j x + tail j (turn k x))

def excess (k j : ℕ) (p : Space) := min (max (cross k p - error k j p.1) 0) 1

theorem measurable (k j : ℕ) : Measurable (excess k j) := by
  have t : Measurable (fun p : Space => turn k p.1) := (continuous_turn k).measurable.comp measurable_fst
  have e (i : ℕ) : Measurable (fun p : Space => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have g : Measurable (cross k) :=
    (((e 0).mul (Angles.phase_meas.comp t)).sub
      ((e k).mul (Angles.phase_meas.comp measurable_fst))).abs
  have a := measurable_tail j
  have b : Measurable (fun p : Space => error k j p.1) :=
    measurable_const.mul ((a.comp measurable_fst).add (a.comp t))
  exact ((g.sub b).max measurable_const).min measurable_const

theorem bounds (k j : ℕ) (p : Space) : excess k j p ∈ Icc 0 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem cost (p : Space) (k : ℕ) :
    Tendsto (fun j => error k j p.1) atTop (𝓝 0) := by
  simpa only [error,add_zero,mul_zero] using
    ((Truncation.decay p.1).add (Truncation.decay (turn k p.1))).const_mul 25

theorem upper {p : Space} {η : ℕ → Measure ℝ} (h : Lift p η) (a : Mixing.typical p.1)
    {c : ℝ} (b : c ∈ Icc (0:ℝ) 1) (k j n : ℕ) :
    excess k j (move n p) ≤ 25 * j *
      (d (direction p.1 n) (value (η n)) (flat c) +
       d (direction p.1 (n+k)) (value (η (n+k))) (flat c)) := by
  have d₁ := Approximation.compare h a b j n
  have d₂ := Approximation.compare h a b j (n+k)
  have e := Approximation.determinant (Angles.bound _) (Angles.bound _) d₁ d₂
  refine (min_le_left _ _).trans (max_le ?_ ?_)
  · simp only [cross,error,move,turn_add,add_zero,Angles.phase]
    linarith only [e]
  exact mul_nonneg (by positivity) (add_nonneg (Distance.nonneg _ _ _) (Distance.nonneg _ _ _))

theorem decays {x : Torus} {y : ℝ} {p : Space}
    (h : Visits.LocalControl.Admissible (e x) y) (m : p ∈ Order.actual x y)
    (a : Mixing.typical p.1) (k j : ℕ) :
    Tendsto (fun n => excess k j (move n p)) atTop (𝓝 0) := by
  obtain ⟨η,l⟩ := exists_lift h m
  obtain ⟨c,b,t⟩ := Flatten.collapse l a
  have r := (t.add (t.comp (tendsto_add_atTop_nat k))).const_mul (25*(j:ℝ))
  rw [zero_add,mul_zero] at r
  exact squeeze_zero (fun n => (bounds k j (move n p)).1) (upper l a b k j) r

end SliceOscillations.Scalars.Cross
