import SliceOscillations.Certified.Exponent

/-! Finite Hausdorff measure at the adjusted exponent and zero measure at the original, slightly larger exponent. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Critical

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Exponent

theorem radial (n : ℕ) : (r n)^Exponent.dim = (25:ℝ)^Exponent.dim / better^n := by
  rw [r,Real.mul_rpow (by norm_num) (rad_pos n).le,radius,scale,
    Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 125),
    mul_comm (n:ℝ) Exponent.dim,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 125),
    precise,div_eq_mul_inv]

theorem local_bound (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) (b : count v y U n ≤ 1) :
    hausdorffMeasure Exponent.dim (slice v y ∩ U) ≤
      ENNReal.ofReal (11 * (r n)^Exponent.dim) := by
  have a := GPCountHausdorff.estimate v y U dim_pos.le
  refine a.trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [eventually_ge_atTop n] with m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have p := Exponent.positive
  have g : (count v y U (n+k):ℝ) ≤ 11 * better^k :=
    (strict_refine v y U n k).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (by exact_mod_cast b)) (by positivity))
  rw [GPCountHausdorff.cost,precise,← ENNReal.ofReal_mul (by positivity),radial]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ (25:ℝ)^Exponent.dim * (11 * better^k / better^(n+k)) := by gcongr
    _ = _ := by rw [pow_add];field_simp

theorem content (v : Circle) (y : ℝ) :
    hausdorffMeasure Exponent.dim (slice v y) ≤ ENNReal.ofReal (11 * (25:ℝ)^Exponent.dim) := by
  have h := local_bound v y univ 0 (Growth.zero v y)
  simpa only [inter_univ,r,radius,scale,pow_zero,inv_one,mul_one] using h

theorem ball (v : Circle) (y : ℝ) (z : ℂ) {R : ℝ} (p : 0 < R) :
    hausdorffMeasure Exponent.dim (slice v y ∩ closedBall z R) ≤
      ENNReal.ofReal (11 * better * R^Exponent.dim) := by
  obtain ⟨n,h,g⟩ := Scales.start p
  refine (local_bound v y _ n (Spacing.single v y z g)).trans (ENNReal.ofReal_le_ofReal ?_)
  have t := Real.rpow_le_rpow (by unfold r;exact mul_nonneg (by norm_num) (rad_pos n).le)
    h dim_pos.le
  rw [Real.mul_rpow (by norm_num) p.le,precise] at t
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left t (by norm_num)

theorem dimension (v : Circle) (y : ℝ) :
    dimH (slice v y) ≤ ENNReal.ofReal Exponent.dim := by
  have t := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (content v y)
  have m := dimH_le_of_hausdorffMeasure_ne_top (d := ⟨Exponent.dim,dim_pos.le⟩) t
  rw [← ENNReal.ofReal_coe_nnreal] at m
  exact m

theorem vanishes (v : Circle) (y : ℝ) : hausdorffMeasure power (slice v y) = 0 := by
  apply hausdorffMeasure_of_dimH_lt (d := ⟨power,power_pos.le⟩)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (dimension v y).trans_lt ((ENNReal.ofReal_lt_ofReal_iff power_pos).mpr improved)

end SliceOscillations.Certified.Critical
