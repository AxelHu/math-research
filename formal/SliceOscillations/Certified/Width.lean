import SliceOscillations.Certified.Signed

/-! Folded coordinates identify the refined support width. Its first term is an explicit piecewise linear function of the signed slope. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Width

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def cost (t : ℝ) := 117-44*t+|44+117*t|

theorem axes {v : Circle} {t : ℝ} (c : Chart.coordinate v t) (m : |t| ≤ 1) :
    Omission.axes (v * spin 1) = cost t * Scale.major v / 125 := by
  have u : 0 < 117-44*t := by linarith [(abs_le.mp m).2]
  obtain ⟨a,b⟩ := Chart.components v
  rw [Omission.axes,a,b,abs_div,abs_div,abs_neg,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<125),cost,Scale.major]
  rcases c with h|h
  · have e := mul_le_of_le_one_left (abs_nonneg (v:ℂ).re) m
    rw [h,show 117*(v:ℂ).re-44*(t*(v:ℂ).re) = (117-44*t)*(v:ℂ).re by ring,
      show 44*(v:ℂ).re+117*(t*(v:ℂ).re) = (44+117*t)*(v:ℂ).re by ring,
      abs_mul,abs_mul,abs_mul,max_eq_left e,abs_of_pos u]
    ring
  have e := mul_le_of_le_one_left (abs_nonneg (v:ℂ).im) m
  rw [h,show 117*(-t*(v:ℂ).im)-44*(v:ℂ).im = -((44+117*t)*(v:ℂ).im) by ring,
    show 44*(-t*(v:ℂ).im)+117*(v:ℂ).im = (117-44*t)*(v:ℂ).im by ring,
    abs_neg,abs_mul,abs_mul,abs_mul,abs_neg,max_eq_right e,abs_of_pos u]
  ring

theorem formula {v : Circle} {t : ℝ} (c : Chart.coordinate v t) (m : |t| ≤ 1) :
    15625 * Signed.width v = 12 * cost t + 125 * Scale.width v := by
  rw [Signed.width,Omission.half,axes c m,Scale.width]
  have p := Scale.positive v
  field_simp
  ring

theorem cost_bound {t l h : ℝ} (a : l ≤ t) (b : t ≤ h) :
    cost t ≤ max (161+73*h) (73-161*l) := by
  unfold cost
  rcases le_total 0 (44+117*t) with r|r
  · rw [abs_of_nonneg r]
    exact le_trans (by linarith) (le_max_left _ _)
  rw [abs_of_nonpos r]
  exact le_trans (by linarith) (le_max_right _ _)

end SliceOscillations.Certified.Width
