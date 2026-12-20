import SliceOscillations.Scalars.Proportions

/-! An invariant scalar is independent of phase. To see this, condition
on any positive-probability range of scalar values and identify the angle marginal. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Independence

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Proportions ProbabilityTheory Visits.LocalControl

def pair (p : Space) := (ratio p,p.1)

theorem measurable_pair : Measurable pair := measurable_ratio.prodMk measurable_fst

variable {μ : Measure Space} [IsProbabilityMeasure μ]

theorem conditional {S : Set Space} (a : Fixed μ) (m : MeasurableSet S)
    (b : move 1 ⁻¹' S =ᵐ[μ] S) (T : Set Torus) (o : MeasurableSet T) :
    μ (S ∩ Prod.fst ⁻¹' T) = μ S * Stationary.base T := by
  by_cases z : μ S = 0
  · rw [z,zero_mul]
    exact measure_mono_null inter_subset_left z
  have r := a.restrict_preimage m
  rw [Measure.restrict_congr_set b] at r
  have c : Fixed (ProbabilityTheory.cond μ S) := r.smul_measure (μ S)⁻¹
  letI := cond_isProbabilityMeasure z
  have e := congrArg (fun ν : Measure Torus => ν T) (Marginal.angular c)
  dsimp only at e
  rw [Measure.map_apply measurable_fst o,cond_apply m] at e
  rw [← e,← mul_assoc,ENNReal.mul_inv_cancel z (measure_ne_top _ _),one_mul]

theorem joint {x : Torus} {y : ℝ} (h : Admissible (e x) y) (a : On (Order.actual x y) μ) :
    μ.map pair = (μ.map ratio).prod Stationary.base := by
  refine (Measure.prod_eq ?_).symm
  intro S T m n
  rw [Measure.map_apply measurable_pair (m.prod n),Measure.map_apply measurable_ratio m]
  have q : move 1 ⁻¹' (ratio ⁻¹' S) =ᵐ[μ] ratio ⁻¹' S := by
    filter_upwards [law h a] with p hp
    exact propext (show ratio (move 1 p) ∈ S ↔ ratio p ∈ S by rw [hp.2.2 1])
  exact conditional a.1 (measurable_ratio m) q _ n

end SliceOscillations.Scalars.Independence
