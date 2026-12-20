import SliceOscillations.Strips.Rate

/-! Finite Hausdorff content at the growth exponent in every direction, including exceptional ones. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Fibres

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Rate

theorem cost (v : Circle) (y : ℝ) (n : ℕ) :
    GPCountHausdorff.cost v y univ power n ≤
      ENNReal.ofReal ((25:ℝ)^power) * ENNReal.ofReal (13 / Rate.base) := by
  rw [GPCountHausdorff.cost,identity]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos pos n)).mpr (total v y n))

theorem content (v : Circle) (y : ℝ) :
    hausdorffMeasure power (slice v y) ≤
    ENNReal.ofReal ((25:ℝ)^power) * ENNReal.ofReal (13 / Rate.base) := by
  have h := GPCountHausdorff.estimate v y univ power_pos.le
  rw [inter_univ] at h
  exact h.trans (liminf_le_of_frequently_le (Eventually.of_forall (cost v y)).frequently)

theorem dimension (v : Circle) (y : ℝ) :
    dimH (slice v y) ≤ ENNReal.ofReal power := by
  have t := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (content v y)
  have m := dimH_le_of_hausdorffMeasure_ne_top (d := ⟨power,power_pos.le⟩) t
  rw [← ENNReal.ofReal_coe_nnreal] at m
  exact m

end SliceOscillations.Strips.Fibres
