import SliceOscillations.Strips.Tail

/-! Normalize the strip by the larger absolute component of the direction.
Near the axis the width bound improves enough to separate adjacent rows. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Strips.Scale

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def major (v : Circle) := max |(v:ℂ).re| |(v:ℂ).im|

def minor (v : Circle) := min |(v:ℂ).re| |(v:ℂ).im|

def ratio (a b : ℝ) := min |a| |b| / max |a| |b|

def slope (v : Circle) := ratio (v:ℂ).re (v:ℂ).im

def width (v : Circle) := (17/124) / major v

theorem unit (v : Circle) : major v ^ 2 + minor v ^ 2 = 1 := by
  have t := Complex.sq_norm (v:ℂ)
  rw [Circle.norm_coe,Complex.normSq_apply,one_pow] at t
  unfold major minor
  rcases le_total |(v:ℂ).re| |(v:ℂ).im| with h|h
  · rw [max_eq_right h,min_eq_left h,sq_abs,sq_abs]
    nlinarith
  rw [max_eq_left h,min_eq_right h,sq_abs,sq_abs]
  nlinarith

theorem nonneg (v : Circle) : 0 ≤ minor v := le_min (abs_nonneg _) (abs_nonneg _)

theorem compare (v : Circle) : minor v ≤ major v :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem positive (v : Circle) : 0 < major v := by
  by_contra! h
  have t := nonneg v
  have u := compare v
  have a := le_antisymm h (t.trans u)
  have b := le_antisymm (u.trans h) t
  have q := unit v
  norm_num [a,b] at q

theorem range (v : Circle) : slope v ∈ Icc 0 1 :=
  ⟨div_nonneg (nonneg v) (positive v).le,(div_le_one (positive v)).mpr (compare v)⟩

theorem small (v : Circle) {c w : ℝ} (h : slope v ≤ c) (p : 0 < w)
    (u : (17/124:ℝ)^2 * (1+c^2) ≤ w^2) : width v ≤ w := by
  have m := (positive v).ne'
  have eq : width v ^ 2 = (17/124:ℝ)^2 * (1+slope v ^ 2) := by
    change ((17/124:ℝ) / major v)^2 = (17/124:ℝ)^2 * (1+(minor v / major v)^2)
    field_simp
    nlinarith [unit v]
  have d := pow_le_pow_left₀ (range v).1 h 2
  rw [← abs_of_pos p]
  exact (le_abs_self _).trans (sq_le_sq.mp (eq.le.trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl d) (by norm_num : 0 ≤ (17/124:ℝ)^2)).trans u)))

theorem whole (v : Circle) : width v ≤ 39/200 :=
  small v (range v).2 (by norm_num) (by norm_num)

theorem axis {v : Circle} (p : slope v ≤ 3/100) : width v ≤ 7/50 :=
  small v p (by norm_num) (by norm_num)

theorem half {v : Circle} (p : slope v ≤ 1/2) : width v ≤ 4/25 :=
  small v p (by norm_num) (by norm_num)

end SliceOscillations.Strips.Scale
