import SliceOscillations.Scalars.Prefix
import SliceOscillations.Scalars.Densities
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Bounded Borel tests form a common class for all projected laws.
Approximation only takes place at the initial phase. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Tests

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Prefix Densities

structure Test (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, ∀ x, |f x| ≤ C

variable {f g : ℝ → ℝ}

theorem comp {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    {r : E → ℝ} (a : Test f) (m : Measurable r) : Integrable (fun z => f (r z)) ν := by
  obtain ⟨C,b⟩ := a.bounded
  refine (integrable_const C).mono' (a.measurable.comp m).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact b _

theorem finite (a : Test f) (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable f ν :=
  comp a measurable_id

theorem residual (η : Measure ℝ) : Test (value η) := by
  refine ⟨Densities.measurable η,1,fun x => ?_⟩
  rw [abs_of_nonneg (bounds η x).1]
  exact (bounds η x).2

theorem difference (a : Test f) (b : Test g) : Test (fun x => |f x - g x|) := by
  obtain ⟨C,u⟩ := a.bounded
  obtain ⟨D,v⟩ := b.bounded
  refine ⟨(a.measurable.sub b.measurable).abs,C+D,fun x => ?_⟩
  rw [abs_abs]
  exact (abs_sub _ _).trans (add_le_add (u x) (v x))

theorem average (a : Test f) (v : Circle) (k : ℕ) : Test (avg v k f) := by
  obtain ⟨C,u⟩ := a.bounded
  refine ⟨Prefix.measurable v k a.measurable,C,fun x => ?_⟩
  rw [avg,abs_mul,abs_of_pos (positive k)]
  refine le_trans ?_ (Prefix.normalize k C).le
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => u _)) (positive k).le

theorem continuous (g : BoundedContinuousFunction ℝ ℝ) : Test g := by
  refine ⟨g.continuous.measurable,‖g‖,fun z => ?_⟩
  simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm z

theorem near (a : Test f) (v : Circle) {ε : ℝ} (p : 0 < ε) :
    ∃ g : BoundedContinuousFunction ℝ ℝ, (∫ z, |f z - g z| ∂sigma v) ≤ ε := by
  obtain ⟨g,u,_⟩ := (finite a (sigma v)).exists_boundedContinuous_integral_sub_le p
  exact ⟨g,by simpa only [Real.norm_eq_abs] using u⟩

end SliceOscillations.Scalars.Tests
