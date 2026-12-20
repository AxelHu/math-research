import SliceOscillations.Spectrum.Annuli
import Mathlib.Analysis.PSeries

/-! In terms of the dyadic index r, no bound by a constant times
‖x‖/(1+r)^(2+δ) can hold across all the small annuli, for any δ > 0. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.LogEnvelope

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real Dyadic PerfectSupport

def weight (K δ : ℝ) (r : ℕ) :=
  Real.sqrt (2 * (3*π/4) * K) * (1 / ((r:ℝ)+1)^(1+δ/2))

theorem summable (K : ℝ) {δ : ℝ} (p : 0 < δ) : Summable (weight K δ) := by
  have s : Summable (fun r : ℕ => 1 / (r:ℝ) ^ (1+δ/2)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have t : Summable (fun r : ℕ => 1 / ((r:ℝ)+1) ^ (1+δ/2)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr s
  exact t.mul_left _

theorem square {K : ℝ} (k : 0 ≤ K) (δ : ℝ) (r : ℕ) :
    weight K δ r ^ 2 = 2 * (3*π/4) * K / ((r:ℝ)+1)^(2+δ) := by
  have eq : (((r:ℝ)+1)^(1+δ/2))^2 = ((r:ℝ)+1)^(2+δ) := by
    rw [sq,← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [weight,mul_pow,Real.sq_sqrt (by positivity),div_pow,one_pow,eq,mul_one_div]

theorem frequent {U : Set Torus} (h : ¬ Summable (amplitudes U))
    {δ : ℝ} (p : 0 < δ) {K : ℝ} (k : 0 ≤ K) :
    ∃ᶠ r : ℕ in atTop, ∀ x ∈ window r, K * ‖x‖ / ((r:ℝ)+1)^(2+δ) < Loss.drop U x := by
  apply (Annuli.frequent h (summable K p)).mono
  intro r u x m
  have h' := u x m
  rw [square k] at h'
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * (2:ℝ)^r)).mp
  apply lt_of_le_of_lt _ h'
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e := (le_div_iff₀ (by positivity : (0:ℝ) < 2^r)).mp m.2
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)) k)

end SliceOscillations.Spectrum.LogEnvelope
