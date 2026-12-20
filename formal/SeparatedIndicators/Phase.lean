import SeparatedIndicators.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
Algebra for the critical window. The phase is written on [0,1].
Its endpoint values agree and its midpoint value is different.
-/

noncomputable section
namespace SeparatedIndicators.Window

def a : ℝ := Real.sqrt 2-1
def v : ℝ := a^2
def cap : ℝ := (1-Real.sqrt (1-v))/(a*(1+a))
def critical : ℝ := 8*(1-Real.sqrt (1-v))/(1+a)
def phase (s : ℝ) := -s+v^(1-s)/(1-v)

theorem a_bounds : 414/1000 < a ∧ a < 415/1000 := by
  unfold a
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem a_pos : 0 < a := by linarith only [a_bounds.1]

theorem v_pos : 0 < v := pow_pos a_pos _

theorem scale_eq : 1-v = 2*a := by
  unfold v a
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem gap_pos : 0 < 1-v := by rw [scale_eq]; exact mul_pos (by norm_num) a_pos

theorem cap_bounds : 3/20 < cap ∧ cap < 1/6 := by
  have hb : 0 < a*(1+a) := mul_pos a_pos (add_pos zero_lt_one a_pos)
  have hs : 909/1000 < Real.sqrt (1-v) ∧ Real.sqrt (1-v) < 9115/10000 := by
    have he := Real.sq_sqrt gap_pos.le
    rw [scale_eq] at he
    rw [scale_eq]
    constructor <;> nlinarith only [he,a_bounds.1,a_bounds.2,Real.sqrt_nonneg (2*a)]
  unfold cap
  rw [lt_div_iff₀ hb,div_lt_iff₀ hb]
  constructor <;> nlinarith only [hs.1,hs.2,a_bounds.1,a_bounds.2,
    sq_nonneg (a-414/1000),mul_nonneg (sub_nonneg.mpr a_bounds.1.le)
      (sub_nonneg.mpr a_bounds.2.le)]

theorem cap_margin : v/(2*(1-v)) < 4/5*cap := by
  rw [scale_eq,div_lt_iff₀ (mul_pos (by norm_num) (mul_pos (by norm_num) a_pos)),v]
  nlinarith only [mul_pos a_pos (sub_pos.mpr cap_bounds.1),
    mul_pos a_pos (sub_pos.mpr a_bounds.2),a_pos]

theorem phase_seam : phase 0 = phase 1 := by
  simp only [phase,sub_zero,Real.rpow_one,sub_self,Real.rpow_zero,neg_zero,zero_add]
  have hp := gap_pos
  field_simp
  ring

theorem phase_origin : phase 0 = a/2 := by
  simp only [phase,sub_zero,Real.rpow_one,neg_zero,zero_add]
  rw [scale_eq,v]
  have hp := a_pos
  field_simp

theorem phase_middle : phase (1/2) = 0 := by
  have he : v^((1:ℝ)/2) = a := by
    rw [← Real.sqrt_eq_rpow,v,Real.sqrt_sq a_pos.le]
  rw [phase,show (1:ℝ)-1/2=1/2 by norm_num,he,scale_eq]
  have hp := a_pos
  field_simp
  ring

theorem phase_nonconstant : phase (1/2) < phase 0 := by
  rw [phase_middle,phase_origin]
  exact half_pos a_pos

theorem critical_eq : critical = 8*a*cap := by
  rw [critical,cap]
  have hp := a_pos
  field_simp

end SeparatedIndicators.Window
