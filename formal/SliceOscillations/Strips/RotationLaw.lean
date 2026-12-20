import SliceOscillations.Strips.Fold

/-! Quadrant symmetries and the actual Gaussian rotation. A heavy direction
forces both neighbouring directions into one of the two light intervals. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.RotationLaw

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Scale Fold

def Edge (t : ℝ) := t ≤ 1/50 ∨ 243/250 ≤ t

theorem flip (a b : ℝ) : ratio (-b) a = ratio a b := by
  rw [ratio,abs_neg,min_comm,max_comm]
  rfl

theorem positive_chart {a b : ℝ} (p : 0 < |a|) (m : |b| ≤ |a|) (w : Edge (ratio a b)) :
    light (ratio (xStep a b) (yStep a b)) := by
  rcases lt_or_gt_of_ne (abs_pos.mp p) with h|h
  · have z := chart (x := -a) (y := -b) (by linarith)
      (by rw [abs_neg,← abs_of_neg h];exact m) (by rw [Fold.neg];exact w)
    rw [show xStep (-a) (-b) = -xStep a b by unfold xStep;ring,
      show yStep (-a) (-b) = -yStep a b by unfold yStep;ring,Fold.neg] at z
    exact z
  exact chart h (by rwa [← abs_of_pos h]) w

theorem all {a b : ℝ} (p : 0 < max |a| |b|) (w : Edge (ratio a b)) :
    light (ratio (xStep a b) (yStep a b)) := by
  rcases le_total |b| |a| with h|h
  · rw [max_eq_left h] at p
    exact positive_chart p h w
  rw [max_eq_right h] at p
  have u := positive_chart (a := -b) (b := a) (by rwa [abs_neg]) (by rwa [abs_neg])
    (by rw [flip];exact w)
  rw [show xStep (-b) a = -yStep a b by unfold xStep yStep;ring,
    show yStep (-b) a = xStep a b by unfold xStep yStep;ring,flip] at u
  exact u

theorem scale_ratio (x y : ℝ) :
    ratio (-(x/125)) (-(y/125)) = ratio x y := by
  have t : 0 < (125:ℝ) := by norm_num
  rw [Fold.neg,ratio,abs_div,abs_div,abs_of_pos t,min_div_div_right t.le,max_div_div_right t.le,
    div_div_div_cancel_right₀ t.ne']
  rfl

theorem turn (v : Circle) :
    Scale.slope (v * spin 1) = ratio (xStep (v:ℂ).re (v:ℂ).im) (yStep (v:ℂ).re (v:ℂ).im) := by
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
  rw [Scale.slope,Circle.coe_mul,Complex.mul_re,Complex.mul_im,a,b]
  symm
  rw [← scale_ratio]
  congr 1 <;> simp only [xStep,yStep] <;> ring

theorem forward {v : Circle} (p : Edge (Scale.slope v)) :
    light (Scale.slope (v * spin 1)) := by
  rw [turn]
  exact all (Scale.positive v) p

theorem inv (v : Circle) : Scale.slope v⁻¹ = Scale.slope v := by
  rw [Scale.slope,Circle.coe_inv_eq_conj,Complex.conj_re,Complex.conj_im,ratio,abs_neg]
  rfl

theorem backward {v : Circle} (p : Edge (Scale.slope (v * spin 1))) :
    light (Scale.slope v) := by
  have u := forward (v := (v * spin 1)⁻¹) (by rw [inv];exact p)
  rwa [mul_inv,mul_assoc,inv_mul_cancel,mul_one,inv] at u

end SliceOscillations.Strips.RotationLaw
