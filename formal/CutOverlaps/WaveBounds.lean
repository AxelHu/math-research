import CutOverlaps.AbsoluteEquality

/-! Directional characteristic functions for centred finite laws. The
quadratic drop only uses a unit bound on the range of phases. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

def wave (x : ℝ) : ℂ := Complex.exp (x*Complex.I)

theorem unit (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [wave,wave,wave,←Complex.exp_conj,←Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  congr 1
  ring

theorem wave_sum {F : Type*} [Fintype F] (f : F → ℝ) :
    wave (∑ i, f i) = ∏ i, wave (f i) := by
  simp only [wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem square_re (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

theorem cos_drop {x : ℝ} (hx : |x| ≤ 1) : Real.cos x ≤ 1-x^2/4 := by
  have a := (abs_le.mp (Real.cos_bound hx)).2
  have b : |x|^4 ≤ |x|^2 :=
    pow_le_pow_of_le_one (abs_nonneg x) hx (by decide)
  rw [sq_abs] at b
  nlinarith [sq_nonneg x]

variable {F : Type*} [Fintype F] (w y : F → ℝ)

def char := ∑ i, (w i : ℂ)*wave (y i)

theorem char_sq :
    ‖char w y‖^2 = ∑ i, ∑ j, w i*w j*Real.cos (y i-y j) := by
  rw [char,square_re,map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,Complex.conj_ofReal,show
      (w i : ℂ)*wave (y i)*((w j : ℂ)*conj (wave (y j))) =
        ((w i*w j : ℝ) : ℂ)*wave (y i-y j) by
          rw [wave_sub,Complex.ofReal_mul]
          ring]
  simp only [Complex.re_ofReal_mul,wave,Complex.exp_ofReal_mul_I_re]

def second := ∑ i, w i*(y i)^2

theorem two_second (h : ∑ i, w i = 1) (a : ∑ i, w i*y i = 0) :
    ∑ i, ∑ j, w i*w j*(y i-y j)^2 = 2*second w y := by
  calc
    _ = ∑ i, (w i*(y i)^2 + w i*second w y) := by
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ j, (w i*(y i)^2*w j - 2*w i*y i*(w j*y j) +
            w i*(w j*(y j)^2)) := sum_congr rfl fun j _ => by ring
        _ = _ := by rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
          ←mul_sum,h,a,second]; ring
    _ = _ := by rw [sum_add_distrib,←sum_mul,h,second]; ring

theorem char_bound (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    (a : ∑ i, w i*y i = 0) (small : ∀ i j, |y i-y j| ≤ 1) :
    ‖char w y‖ ≤ Real.exp (-second w y/4) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [char_sq,pow_two,←Real.exp_add]
  calc
    _ ≤ ∑ i, ∑ j, (w i*w j - w i*w j*(y i-y j)^2/4) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have t := mul_le_mul_of_nonneg_left (cos_drop (small i j))
        (mul_nonneg (hw i) (hw j))
      linarith
    _ = -second w y/4 + -second w y/4 + 1 := by
      simp only [sum_sub_distrib,←sum_div,←mul_sum,h,mul_one,two_second w y h a]
      ring
    _ ≤ _ := Real.add_one_le_exp _

end CutOverlaps.Dictionary.Packet
