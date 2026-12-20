import ThreeIndicators.Minorant
import ThreeIndicators.Representation

/-! Exact identities for the two-sided Taylor bounds along (1+u,1,1). -/

noncomputable section
namespace ThreeIndicators
open Formula

namespace Formula

@[simp] theorem eval_144 (u v : ℝ) : eval u v 144 = 144 := by
  simpa using eval_number u v 144
@[simp] theorem eval_1467 (u v : ℝ) : eval u v 1467 = 1467 := by
  simpa using eval_number u v 1467
@[simp] theorem eval_1029 (u v : ℝ) : eval u v 1029 = 1029 := by
  simpa using eval_number u v 1029
@[simp] theorem eval_3606 (u v : ℝ) : eval u v 3606 = 3606 := by
  simpa using eval_number u v 3606
@[simp] theorem eval_565 (u v : ℝ) : eval u v 565 = 565 := by
  simpa using eval_number u v 565
@[simp] theorem eval_1535 (u v : ℝ) : eval u v 1535 = 1535 := by
  simpa using eval_number u v 1535
@[simp] theorem eval_427 (u v : ℝ) : eval u v 427 = 427 := by
  simpa using eval_number u v 427
@[simp] theorem eval_819 (u v : ℝ) : eval u v 819 = 819 := by
  simpa using eval_number u v 819
@[simp] theorem eval_449 (u v : ℝ) : eval u v 449 = 449 := by
  simpa using eval_number u v 449
@[simp] theorem eval_5760 (u v : ℝ) : eval u v 5760 = 5760 := by
  simpa using eval_number u v 5760

end Formula

def gamma : ℝ :=
  (1467*Real.sqrt 2+1029*Real.sqrt 2*Real.sqrt 3-3606-565*Real.sqrt 3)/144

def delta : ℝ :=
  (1535+427*Real.sqrt 3-819*Real.sqrt 2-449*Real.sqrt 2*Real.sqrt 3)/576

theorem gamma_positive : 0 < gamma := by
  unfold gamma
  linarith only [bounds_two.1,bounds_three.2,bounds_six.1]

theorem delta_positive : 0 < delta := by
  unfold delta
  linarith only [bounds_two.2,bounds_three.1,bounds_six.2]

def remainder (u t : ℝ) := (gain-t)*(1+u)^2 - chi*u^2

variable {u a : ℝ} {r : Ratio}

theorem cubic_identity (hr : Represents u 0 r a) :
    (cubicCheck r).num.eval u 0 - (cubicCheck r).den.eval u 0 =
      144*r.den.eval u 0*(gamma*u^3 - remainder u a) := by
  simp [cubicCheck,hr.eq,gamma,remainder,gain,chi]
  ring

theorem quartic_identity (hr : Represents u 0 r a) :
    (quarticCheck r).num.eval u 0 - (quarticCheck r).den.eval u 0 =
      576*r.den.eval u 0*(remainder u a - (gamma*u^3-delta*u^4)) := by
  have h := cubic_identity hr
  simp only [quarticCheck,eval_add,eval_mul,eval_4,eval_1535,eval_427,eval_819,eval_449,
    eval_root₂,eval_root₃,eval_sq,eval_gap₁]
  unfold delta
  linear_combination -4*h

theorem cubic_upper (hu : 0 ≤ u) : remainder u (minorant (1+u) 1 1) ≤ gamma*u^3 := by
  have h := sub_nonneg.mpr (valid_sound sharp_calculation hu (le_refl 0))
  have h₀ := represents_lowerLine hu
  rw [upperResidual,cubic_identity h₀] at h
  have := h₀.pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

theorem quartic_lower (hu : 0 ≤ u) :
    gamma*u^3-delta*u^4 ≤ remainder u (majorant (1+u) 1 1) := by
  have h := sub_nonneg.mpr (valid_sound sharp_lower_calculation hu (le_refl 0))
  have h₀ := represents_upperLine hu
  rw [lowerResidual,quartic_identity h₀] at h
  have := h₀.pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

theorem fifth_upper (hu : 0 ≤ u) :
    remainder u (minorant (1+u) 1 1) ≤ gamma*u^3-delta*u^4+10*u^5 := by
  have h := valid_sound fifth_calculation hu (le_refl 0)
  have h₀ := represents_lowerLine hu
  have h₁ := quartic_identity h₀
  simp only [fifthResidual,eval_add,eval_mul,eval_5760,eval_sq,eval_cube,eval_gap₁] at h
  have hh : 0 ≤ 576*lowerLine.den.eval u 0*
      (gamma*u^3-delta*u^4+10*u^5 - remainder u (minorant (1+u) 1 1)) := by
    linarith only [h,h₁]
  have := h₀.pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

end ThreeIndicators
