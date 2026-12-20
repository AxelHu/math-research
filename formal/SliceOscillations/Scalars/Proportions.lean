import SliceOscillations.Scalars.Cross
import SliceOscillations.Scalars.Stationarity

/-! Every stationary lift is carried by records proportional to the
angular length graph. The scalar is recovered from the current coordinate. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Proportions

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Distribution Visits.LocalControl

def ratio (p : Space) := p.2 0 / Angles.phase p.1

def draw (c : ℝ) (x : Torus) : Space := (x,fun i => c * Angles.phase (turn i x))

theorem measurable_ratio : Measurable ratio :=
  ((measurable_pi_apply 0).comp measurable_snd).div (Angles.phase_meas.comp measurable_fst)

theorem first (x : Torus) : turn 0 x = x := by simp [turn]

theorem move_draw (c : ℝ) (x : Torus) (i : ℕ) : move i (draw c x) = draw c (turn i x) := by
  simp only [move,draw,turn_add]

theorem read {x : Torus} (a : 0 < Angles.phase x) (c : ℝ) :
    ratio (draw c x) = c := by
  rw [ratio,draw]
  simp only [first,mul_div_cancel_right₀ _ a.ne']

variable {x : Torus} {y : ℝ} {μ : Measure Space} [IsProbabilityMeasure μ]

theorem zeros (h : Admissible (e x) y) (a : On (Order.actual x y) μ) (k j : ℕ) :
    ∀ᵐ p ∂μ, Cross.excess k j p = 0 := by
  refine Stationarity.zero a.1 (Cross.measurable k j) (Cross.bounds k j) ?_
  filter_upwards [a.2,Stationarity.typical a.1] with p m t
  exact Cross.decays h m t k j

theorem collinear (h : Admissible (e x) y) (a : On (Order.actual x y) μ) :
    ∀ᵐ p ∂μ, ∀ k : ℕ, p.2 0 * Angles.phase (turn k p.1) = p.2 k * Angles.phase p.1 := by
  refine ae_all_iff.mpr fun k => ?_
  filter_upwards [ae_all_iff.mpr (zeros h a k)] with p u
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto' (Cross.cost p k) fun j => ?_
  have v : min (max (Cross.cross k p - Cross.error k j p.1) 0) 1 ≤ 0 := (u j).le
  exact sub_nonpos.mp ((max_le_iff.mp ((min_le_iff.mp v).resolve_right (by norm_num))).1)

theorem law (h : Admissible (e x) y) (a : On (Order.actual x y) μ) :
    ∀ᵐ p ∂μ, ratio p ∈ Icc (0:ℝ) 1 ∧ draw (ratio p) p.1 = p ∧
      ∀ i : ℕ, ratio (move i p) = ratio p := by
  filter_upwards [collinear h a,a.2,Stationarity.typical a.1] with p q m t
  have b := Order.current h m
  have r (i : ℕ) : 0 < Angles.phase (turn i p.1) := (t i).2.2
  have l : 0 < Angles.phase p.1 := by simpa only [first] using r 0
  refine ⟨⟨div_nonneg b.1 l.le,(div_le_one l).mpr b.2⟩,?_,?_⟩
  · refine Prod.ext rfl (funext fun i => ?_)
    change p.2 0 / Angles.phase p.1 * Angles.phase (turn i p.1) = p.2 i
    rw [div_mul_eq_mul_div,q,mul_div_cancel_right₀ _ l.ne']
  intro i
  change p.2 (i+0) / Angles.phase (turn i p.1) = p.2 0 / Angles.phase p.1
  exact (div_eq_div_iff (r i).ne' l.ne').mpr (q i).symm

end SliceOscillations.Scalars.Proportions
