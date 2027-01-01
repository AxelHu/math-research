import PNSlopeMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # An elementary linearization error and periodic digit products -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

theorem wave_lip (x y : ℝ) : ‖wave x - wave y‖ ≤ 2*Real.pi*|x-y| := by
  have id : wave x - wave y = (wave (x-y)-1)*wave y := by
    rw [sub_mul,← wave_add,sub_add_cancel, one_mul]
  rw [id,norm_mul,wave_unit,mul_one]
  have e : wave (x-y) = Complex.exp (Complex.I * ((2*Real.pi*(x-y):ℝ):ℂ)) := by
    unfold wave
    congr 1
    push_cast
    ring
  rw [e]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at h
  exact h

theorem compare_wave {a b : ℂ} (ha : ‖a‖ ≤ 1) (x y : ℝ) :
    ‖b * wave y - a * wave x‖ ≤ ‖b-a‖ + 2*Real.pi*|y-x| := by
  have id : b * wave y - a * wave x = (b-a)*wave y + a*(wave y-wave x) := by ring
  rw [id]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,wave_unit,mul_one]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (wave_lip y x))

theorem wave_scale_fract (b i : ℕ) (x : ℝ) :
    wave ((b:ℝ)^i*Int.fract x) = wave ((b:ℝ)^i*x) := by
  have id : (b:ℝ)^i*x = (b:ℝ)^i*Int.fract x + (((b:ℤ)^i*⌊x⌋):ℤ) := by
    push_cast
    rw [← mul_add,add_comm (Int.fract _),Int.floor_add_fract]
  rw [id,wave_add,wave_int,mul_one]

theorem periodic_test {b : ℕ} {a : ℝ} (D : Noise b) (eq : D.phi = major a)
    (n : ℕ) (x : ℝ) : D.test n (Int.fract x) = D.test n x := by
  unfold Noise.test
  refine prod_congr rfl (fun i _ => ?_)
  rw [eq,major,major,wave_scale_fract]

theorem scaled_cf {b : ℕ} {a : ℝ} (P : Digits b a) (hb : 1 < b) (ha : 0 < a)
    (D : Noise b) (eq : D.phi = major a) (n : ℕ) (h : ℝ) :
    ‖fourier (P.tail 0) ((b:ℝ)^n*h)‖ ≤ D.test n h := by
  let F := P.toCF hb
  refine D.mixed (fun j x => ‖F.value j x‖) F.bound ?_ 0 n h
  intro j x
  rw [eq]
  exact F.loss hb ha j x

end Normality
