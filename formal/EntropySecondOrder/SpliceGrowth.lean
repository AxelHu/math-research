import EntropySecondOrder.Splice

/-!
# Integrating the differential inequality before comparison
-/

noncomputable section
open Filter Real Set
open scoped Topology

namespace EntropySecondOrder

variable {C a da : ℝ}

theorem splice_growth (hC : 63 ≤ C) (ha : 0 ≤ a)
    (hd : max (1-exp (-a)) (1-63*exp (-2*a)) ≤ da) :
    2 * splice C (exp a) ≤ spliceSlope C (exp a) * (exp a * da) := by
  have hp : 1 < C := lt_of_lt_of_le (by norm_num) hC
  have hx := exp_pos a
  have hv := Real.one_le_exp_iff.mpr ha
  rcases le_total (exp a) C with h|h
  · rw [splice_low h,spliceSlope_low h]
    have he := mul_le_mul_of_nonneg_left (le_of_max_le_left hd) hx.le
    rw [mul_sub, mul_one,← exp_add,add_neg_cancel,exp_zero] at he
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hv)]
  · have h₀ : 0 < C := zero_lt_one.trans hp
    rw [splice_high h₀ h,spliceSlope_high h₀ h,div_mul_eq_mul_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h₀.le
    have he := mul_le_mul_of_nonneg_left (le_of_max_le_right hd) (sq_nonneg (exp a))
    rw [mul_sub,mul_one,mul_left_comm (exp a ^ 2) (63:ℝ),sq,← exp_add,← exp_add,
      show a+a+ -2*a = 0 by ring,exp_zero,exp_add] at he
    have hq : exp a ^ 2 - C ≤ exp a ^ 2 * da := by linarith only [he,hC]
    linarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hp.le)]

theorem splice_compare {A A' : ℝ → ℝ} (hC : 63 ≤ C)
    (hc : ∀ t, HasDerivAt A (A' t) t) (ha : ∀ t, 0 ≤ A t)
    (hd : ∀ t, 0 ≤ t → max (1-exp (-A t)) (1-63*exp (-2*A t)) ≤ A' t)
    {s : ℝ} (hs : 0 ≤ s) :
    exp (2*s) * splice C (exp (A 0)) ≤ splice C (exp (A s)) := by
  let F := fun t => exp (-2*t) * splice C (exp (A t))
  have d (t : ℝ) : HasDerivAt F (exp (-2*t) *
      (spliceSlope C (exp (A t)) * (exp (A t) * A' t) - 2 * splice C (exp (A t)))) t := by
    have h₀ : 0 < C := by linarith only [hC]
    convert (((hasDerivAt_id' t).const_mul (-2)).exp).mul
      ((splice_deriv h₀ (exp (A t))).comp t (hc t).exp) using 1
    simp only [Function.comp_apply]
    ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (continuous_iff_continuousAt.mpr (fun t => (d t).continuousAt)).continuousOn
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [(d t).deriv]
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (splice_growth hC (ha t) (hd t ht.le)))
  have he := hm self_mem_Ici hs hs
  simp only [F,mul_zero,exp_zero,one_mul] at he
  rw [neg_mul,exp_neg,le_inv_mul_iff₀ (exp_pos _)] at he
  exact he

end EntropySecondOrder
