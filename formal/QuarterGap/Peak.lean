import QuarterGap.Contact
import Mathlib.Data.Real.Sqrt

/-! The optimal relative order, the strict quarter ceiling and the
algebra of the limiting sharp profiles. -/

noncomputable section

namespace QuarterGap

def peak (a : ℝ) := a / (1+Real.sqrt a)^2

theorem envelope_peak {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hv' : v < 1) :
    envelope a v ≤ peak a := by
  have hs := Real.sq_sqrt ha.le
  have ht := sub_pos.mpr hv'
  have hd : 0 < 1-v+a*v := by positivity
  have hp : 0 < (1+Real.sqrt a)^2 := by positivity
  rw [envelope,peak,div_le_div_iff₀ hd hp]
  have h : v*(1-v)*(1+Real.sqrt a)^2 ≤ 1-v+a*v := by
    linarith [sq_nonneg (1-(1+Real.sqrt a)*v),congrArg (fun t => v*t) hs]
  linarith [mul_le_mul_of_nonneg_left h ha.le]

theorem peak_order {a : ℝ} (ha : 0 < a) :
    let v := 1 / (1+Real.sqrt a)
    0 < v ∧ v < 1 ∧ envelope a v = peak a := by
  have hs := Real.sqrt_pos_of_pos ha
  have h₁ : 0 < 1 / (1+Real.sqrt a) := by positivity
  have h₂ : 1 / (1+Real.sqrt a) < 1 :=
    (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hs)
  refine ⟨h₁,h₂,?_⟩
  let v := 1 / (1+Real.sqrt a)
  have h₃ : 0 < 1-v+a*v := add_pos (sub_pos.mpr h₂) (mul_pos ha h₁)
  change envelope a v = peak a
  rw [envelope,peak,div_eq_div_iff h₃.ne' (by positivity)]
  have he : v*(1+Real.sqrt a) = 1 := div_mul_cancel₀ _ (by positivity)
  have hx : v*(1-v)*(1+Real.sqrt a)^2 = 1-v+a*v := by
    linarith [congrArg (fun t => v*t) (Real.sq_sqrt ha.le),
      congrArg (fun t => t^2) he]
  linarith [congrArg (fun t => a*t) hx]

theorem strict_quarter {a : ℝ} (ha : 0 < a) (ha' : a < 1) : peak a < 1/4 := by
  have hs := Real.sqrt_nonneg a
  have ht := Real.sq_sqrt ha.le
  have hu : Real.sqrt a < 1 := by nlinarith
  rw [peak,div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1 + 3 * Real.sqrt a by positivity)]

theorem exact_profile {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hv' : v < 1) :
    let r := (1-v)/(1-v+a*v)
    let L := 1-(1-a)*r
    0 < r ∧ r < 1 ∧ 1-L*v = r ∧
      1-(1-r)*v-max r (1-L*v) = envelope a v := by
  have ht := sub_pos.mpr hv'
  have hd : 0 < 1-v+a*v := by positivity
  let r := (1-v)/(1-v+a*v)
  have hr : r*(1-v+a*v) = 1-v := div_mul_cancel₀ _ hd.ne'
  have h₁ : 0 < r := div_pos ht hd
  have h₂ : r < 1 := (div_lt_one hd).mpr (lt_add_of_pos_right _ (mul_pos ha hv))
  have he : 1-(1-(1-a)*r)*v = r := by linarith
  refine ⟨h₁,h₂,he,?_⟩
  change 1-(1-r)*v-max r (1-(1-(1-a)*r)*v) = _
  rw [he,max_self,envelope,eq_div_iff hd.ne']
  linarith [congrArg (fun t => v*t) hr]

end QuarterGap
