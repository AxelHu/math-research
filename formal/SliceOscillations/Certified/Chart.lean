import SliceOscillations.Strips

/-! A signed slope modulo a quarter turn. Both endpoints represent the same chart boundary. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Chart

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def coordinate (v : Circle) (t : ℝ) : Prop :=
  (v:ℂ).im = t*(v:ℂ).re ∨ (v:ℂ).re = -t*(v:ℂ).im

theorem exists_coordinate (v : Circle) :
    ∃ t : ℝ, |t| ≤ 1 ∧ coordinate v t := by
  have p := Scale.positive v
  unfold Scale.major at p
  rcases le_total |(v:ℂ).im| |(v:ℂ).re| with h|h
  · rw [max_eq_left h] at p
    refine ⟨(v:ℂ).im / (v:ℂ).re,?_,Or.inl (div_mul_cancel₀ _ (abs_pos.mp p)).symm⟩
    rw [abs_div]
    exact (div_le_one p).mpr h
  rw [max_eq_right h] at p
  refine ⟨-((v:ℂ).re / (v:ℂ).im),?_,Or.inr ?_⟩
  · rw [abs_neg,abs_div]
    exact (div_le_one p).mpr h
  rw [neg_neg,div_mul_cancel₀ _ (abs_pos.mp p)]

theorem major_minor {v : Circle} {t : ℝ} (m : |t| ≤ 1) (c : coordinate v t) :
    Scale.minor v = |t| * Scale.major v := by
  unfold Scale.minor Scale.major
  rcases c with h|h
  · have e := mul_le_of_le_one_left (abs_nonneg (v:ℂ).re) m
    rw [h,abs_mul,min_eq_right e,max_eq_left e]
  have e := mul_le_of_le_one_left (abs_nonneg (v:ℂ).im) m
  rw [h,abs_mul,abs_neg,min_eq_left e,max_eq_right e]

theorem folded {v : Circle} {t : ℝ} (m : |t| ≤ 1) (c : coordinate v t) :
    Scale.slope v = |t| := by
  change Scale.minor v / Scale.major v = _
  rw [major_minor m c,mul_div_cancel_right₀ _ (Scale.positive v).ne']

theorem components (v : Circle) :
    (↑(v * spin 1):ℂ).re = -(117*(v:ℂ).re-44*(v:ℂ).im)/125 ∧
    (↑(v * spin 1):ℂ).im = -(44*(v:ℂ).re+117*(v:ℂ).im)/125 := by
  have a : ((spin 1:Circle):ℂ).re = -117/125 := by
    rw [spin,pow_one,Circle.coe_inv_eq_conj,Complex.conj_re]
    change (tiny.b / (tiny.N:ℂ)).re = _
    rw [Complex.div_ofReal_re]
    rfl
  have b : ((spin 1:Circle):ℂ).im = -44/125 := by
    rw [spin,pow_one,Circle.coe_inv_eq_conj,Complex.conj_im]
    change -(tiny.b / (tiny.N:ℂ)).im = _
    rw [Complex.div_ofReal_im,neg_div]
    rfl
  rw [Circle.coe_mul,Complex.mul_re,Complex.mul_im,a,b]
  constructor <;> ring

def front (t : ℝ) := (44+117*t)/(117-44*t)

def side (t : ℝ) := (44*t-117)/(44+117*t)

theorem front_step {v : Circle} {t : ℝ} (c : coordinate v t) (m : 0 < 117-44*t) :
    coordinate (v * spin 1) (front t) := by
  obtain ⟨a,b⟩ := components v
  have f : front t * (117-44*t) = 44+117*t := div_mul_cancel₀ _ m.ne'
  unfold coordinate
  rw [a,b]
  rcases c with k|k
  · left
    rw [k]
    linear_combination ((v:ℂ).re/125) * f
  right
  rw [k]
  linear_combination (-(v:ℂ).im/125) * f

theorem side_step {v : Circle} {t : ℝ} (c : coordinate v t) (m : 0 < 44+117*t) :
    coordinate (v * spin 1) (side t) := by
  obtain ⟨a,b⟩ := components v
  have f : side t * (44+117*t) = 44*t-117 := div_mul_cancel₀ _ m.ne'
  unfold coordinate
  rw [a,b]
  rcases c with k|k
  · right
    rw [k]
    linear_combination (-(v:ℂ).re/125) * f
  left
  rw [k]
  linear_combination (-(v:ℂ).im/125) * f

end SliceOscillations.Certified.Chart
