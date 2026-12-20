import SliceOscillations.Paths.Unique

/-! The two extremizing measures are ergodic factors of the angular
rotation and are mutually singular. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Endpoints

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Stationary

theorem rotation : Ergodic (turn 1) Stationary.base := by
  have t : turn 1 = fun x => x + Rotation.shift := by funext x;rw [turn,one_smul]
  rw [t]
  exact Rotation.ergodic.smul_measure _

theorem high : Ergodic (move 1) upper := by
  have w : MeasurePreserving Tracks.graph Stationary.base upper := ⟨measurable_graph,rfl⟩
  exact w.ergodic_of_ergodic_semiconj rotation (continuous_move 1).measurable
    (fun z => (move_graph z 1).symm)

theorem low : Ergodic (move 1) lower := by
  have w : MeasurePreserving Tracks.zero Stationary.base lower :=
    ⟨Tracks.continuous_zero.measurable,rfl⟩
  exact w.ergodic_of_ergodic_semiconj rotation (continuous_move 1).measurable
    (fun z => (move_zero z 1).symm)

theorem disjoint : upper ⟂ₘ lower := by
  refine ⟨range Tracks.zero,Minimal.closed_zero.measurableSet,Support.singular,?_⟩
  rw [← Support.lower_support]
  exact measure_compl_support

end SliceOscillations.Paths.Endpoints
