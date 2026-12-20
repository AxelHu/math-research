import SliceOscillations.Strips

/-! Resolve the next omitted digit before applying a circular tail bound. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Omission

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def axes (v : Circle) := |(v:ℂ).re| + |(v:ℂ).im|

def half (v : Circle) := (6 * axes (v * spin 1) + 17/248) / 125

theorem digit (v : Circle) (a : Letter) : |project v (tiny.digit a)| ≤ 6 * axes v := by
  have p := coord_bound (GaussianPins.pair 6 a).1
  have q := coord_bound (GaussianPins.pair 6 a).2
  change |(v:ℂ).re * (coord (GaussianPins.pair 6 a).1:ℝ) -
    (v:ℂ).im * (coord (GaussianPins.pair 6 a).2:ℝ)| ≤ _
  norm_num at p q
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,axes,mul_add,mul_comm 6,mul_comm 6]
  exact add_le_add (mul_le_mul_of_nonneg_left p (abs_nonneg _))
    (mul_le_mul_of_nonneg_left q (abs_nonneg _))

theorem shift (v : Circle) (z : ℂ) :
    project v (tiny.b⁻¹*z) = project (v * spin 1) z / 125 := by
  have h := GPWords.base 1
  rw [pow_one,scale,pow_one] at h
  rw [h,project,project,Circle.coe_mul,
    show (v:ℂ) * (↑((125:ℝ)⁻¹) * (↑(spin 1):ℂ) * z) =
       ↑((125:ℝ)⁻¹) * ((v:ℂ) * (↑(spin 1):ℂ) * z) by ring,Complex.re_ofReal_mul]
  ring

theorem tail (v : Circle) (x : Stream) :
    |project v (tiny.b⁻¹ * tiny.code x)| ≤ half v := by
  let z := tiny.b⁻¹*tiny.code (fun j => x (j+1))
  let u := v * spin 1
  have p : |project u z| ≤ 17/248 :=
    (projection_le _ _).trans (Tail.tail _)
  have a : project u (tiny.digit (x 0) + z) = project u (tiny.digit (x 0)) + project u z := by
    rw [project,project,project,mul_add,Complex.add_re]
  rw [shift,tiny.shift x,System.step,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 125)]
  change |project u (tiny.digit (x 0)+z)|/125 ≤ _
  rw [a,half]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (digit u _) p))
    (by norm_num)

variable {v : Circle} {y : ℝ} {a b : Word 1}

theorem close (m : a ∈ hit v y univ 1) :
    |project v (tiny.digit (a 0))-y| ≤ half v := by
  obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩ := (hit_iff (n := 1) (w := a) (v := v) (y := y)).mp m
  rw [System.wordMap,System.wordMap,System.step,← difference,
    show tiny.digit (a 0)-(tiny.digit (a 0)+tiny.b⁻¹*tiny.code x) =
      -(tiny.b⁻¹*tiny.code x) by abel]
  rw [project,mul_neg,Complex.neg_re,abs_neg]
  exact tail v x

theorem strip (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    |project v (tiny.digit (a 0)) - project v (tiny.digit (b 0))| ≤ 2 * half v := by
  have u := abs_le.mp (close (a := a) (v := v) (y := y) p)
  have t := abs_le.mp (close (a := b) (v := v) (y := y) q)
  exact abs_le.mpr ⟨by linarith [u.1,t.2],by linarith [u.2,t.1]⟩

end SliceOscillations.Certified.Omission
