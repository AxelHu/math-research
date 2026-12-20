import SliceOscillations.Spectrum.Loss
import Mathlib.Analysis.PSeries

/-! An all-returns obstruction follows from the divergent second
spectral moment. The proof works with finite subsums and the chord bound. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Quadratic

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real
open PerfectSupport

def moment (U : Set Torus) (j : ℤ) := (j:ℝ)^2 * amplitudes U j ^ 2

theorem positive (U : Set Torus) (j : ℤ) : 0 ≤ moment U j :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem basic {a b : ℝ} (p : 0 ≤ a) (h : 0 < b) : a ≤ b*a^2 + 1/b := by
  apply (mul_le_mul_iff_right₀ h).mp
  rw [mul_add,mul_one_div_cancel h.ne']
  nlinarith [sq_nonneg (b*a-1),mul_nonneg h.le p]

theorem divergent {U : Set Torus} (h : ¬ Summable (amplitudes U)) :
    ¬ Summable (moment U) := by
  intro s
  apply h
  have r : Summable (fun j : ℤ => 1/(j:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  apply Summable.of_nonneg_of_le (Loss.nonneg U) _ (s.add r)
  intro j
  by_cases z : j = 0
  · simp [z,moment,Loss.zero]
  exact basic (Loss.nonneg U j) (sq_pos_of_ne_zero (by exact_mod_cast z : (j:ℝ) ≠ 0))

theorem finite {U : Set Torus} (h : ¬ Summable (amplitudes U)) (K : ℝ) :
    ∃ s : Finset ℤ, K < ∑ j ∈ s, moment U j := by
  by_contra! b
  exact divergent h (summable_of_sum_le (positive U) b)

theorem point (U : Set Torus) (j : ℤ) :
    ∀ᶠ x : Torus in 𝓝 0,
      2 / π^2 * ‖x‖^2 * moment U j ≤ Loss.term U j x := by
  have a : Continuous (fun x : Torus => |(j:ℝ)| * ‖x‖) :=
    continuous_const.mul continuous_norm
  have b : |(j:ℝ)| * ‖(0 : Torus)‖ < π := by simpa using Real.pi_pos
  filter_upwards [a.continuousAt (gt_mem_nhds b)] with x hx
  have q := Radians.small (x := |(j:ℝ)| * ‖x‖) (by positivity) (le_of_lt hx)
  have r := mul_le_mul_of_nonneg_left q (sq_nonneg (amplitudes U j))
  rw [mul_pow,sq_abs] at r
  unfold Loss.term moment
  exact le_trans (le_of_eq (by ring)) r

theorem all_returns {U : Set Torus} (h : ¬ Summable (amplitudes U)) :
    Tendsto (fun x => Loss.drop U x / ‖x‖^2) (𝓝[≠] (0:Torus)) atTop := by
  apply Filter.tendsto_atTop.2
  intro K
  have p : 0 < 2 / π^2 := by positivity
  obtain ⟨s,b⟩ := finite h (K / (2 / π^2))
  have a : ∀ᶠ x : Torus in 𝓝 0, ∀ j ∈ s,
      2 / π^2 * ‖x‖^2 * moment U j ≤ Loss.term U j x :=
    (eventually_all_finset s).mpr fun j _ => point U j
  filter_upwards [a.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x u hx
  have v : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [le_div_iff₀ v]
  apply le_trans _ (Loss.subsum U x s)
  apply le_trans _ (Finset.sum_le_sum u)
  rw [← Finset.mul_sum,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀' p).mp b).le v.le

end SliceOscillations.Spectrum.Quadratic
