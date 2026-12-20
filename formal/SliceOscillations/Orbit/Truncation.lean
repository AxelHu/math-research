import SliceOscillations.Spectrum

/-! Regularizing the distance to a return gives continuous minorants
of the divergent observable, exactly equal to it outside a shrinking ball. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.Truncation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Spectrum

def value (U : Set Torus) (x : Torus) :=
  Real.sqrt (Loss.drop U x / ‖x‖) / ‖x‖

def radius (n : ℕ) := ((n:ℝ)+1)⁻¹

def floorDist (n : ℕ) (x : Torus) := max ‖x‖ (radius n)

def approx (U : Set Torus) (n : ℕ) (x : Torus) :=
  Real.sqrt (Loss.drop U x / floorDist n x) / floorDist n x

theorem vanish (U : Set Torus) : Loss.drop U 0 = 0 := by
  simp [Loss.drop,Loss.term]

theorem positive (n : ℕ) (x : Torus) : 0 < floorDist n x :=
  lt_of_lt_of_le (show 0 < radius n by unfold radius; positivity) (le_max_right _ _)

theorem limit : Tendsto radius atTop (𝓝 0) := by
  simpa only [radius,Nat.cast_add,Nat.cast_one,comp_def] using
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

theorem nonneg (U : Set Torus) (n : ℕ) (x : Torus) : 0 ≤ approx U n x :=
  div_nonneg (Real.sqrt_nonneg _) (positive _ _).le

theorem lower (U : Set Torus) (n : ℕ) (x : Torus) : approx U n x ≤ value U x := by
  by_cases h : x = 0
  · simp [h,approx,value,vanish]
  have p := norm_pos_iff.mpr h
  have d : ‖x‖ ≤ floorDist n x := le_max_left _ _
  have a : 0 ≤ Loss.drop U x := tsum_nonneg fun j => Loss.positive U j x
  exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) p d).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left a p d)) p.le)

theorem continuous (U : Set Torus) (n : ℕ) : Continuous (approx U n) := by
  have c : Continuous (floorDist n) := continuous_norm.max continuous_const
  have z : ∀ x, floorDist n x ≠ 0 := fun x => (positive n x).ne'
  exact (Real.continuous_sqrt.comp ((Loss.continuous U).div c z)).div c z

theorem exact_outside (U : Set Torus) (n : ℕ) {x : Torus} (h : radius n ≤ ‖x‖) :
    approx U n x = value U x := by
  rw [approx,floorDist,max_eq_left h,value]

theorem point (U : Set Torus) (x : Torus) :
    Tendsto (fun n => approx U n x) atTop (𝓝 (value U x)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : x = 0
  · exact Eventually.of_forall fun n => by simp [h,approx,value,vanish]
  filter_upwards [limit.eventually (gt_mem_nhds (norm_pos_iff.mpr h))] with n hn
  exact (exact_outside U n (le_of_lt hn)).symm

end SliceOscillations.Orbit.Truncation
