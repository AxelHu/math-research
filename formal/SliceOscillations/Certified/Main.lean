import SliceOscillations.Certified.Covers
import SliceOscillations.Certified.Critical
import SliceOscillations.Certified.Applications

/-! The local bounds retain the old sharp short-scale estimates and improve the exponent simultaneously for every slice. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Main

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Exponent

theorem pair (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U n ≤ count v y U (n+k) ∧
    count v y U (n+1) ≤ 13 * count v y U n ∧
    count v y U (n+2) ≤ count v y U n * 52 ∧
    count v y U (n+k) * 4^k ≤ 10 * count v y U n * 15^k ∧
    count v y U (n+k) * 4000000^k ≤ 11 * count v y U n * 14999985^k :=
  ⟨Local.lower v y U n k,Strips.Main.local_one v y U n,Strips.Main.local_two v y U n,
    growth v y U n k,strict_growth v y U n k⟩

theorem upper (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k):ℝ) ≤ min (10 * lam^k) (11 * better^k) * count v y U n := by
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _),mul_right_comm,mul_right_comm 11]
  exact le_min (Exponent.refine _ _ _ _ _) (strict_refine _ _ _ _ _)

theorem geometry (v : Circle) (y : ℝ) :
    dimH (slice v y) ≤ ENNReal.ofReal Exponent.dim ∧
    hausdorffMeasure Exponent.dim (slice v y) ≤ ENNReal.ofReal (11 * (25:ℝ)^Exponent.dim) ∧
    hausdorffMeasure power (slice v y) = 0 :=
  ⟨Critical.dimension v y,Critical.content v y,Critical.vanishes v y⟩

end SliceOscillations.Certified.Main
