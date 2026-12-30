module

public import OrderedPhases.Loss

@[expose] public section

/-!
# Exact logarithmic cost of a ratio bound

For 0 < v ≤ s ≤ 1 and s ≤ N v, the loss of v is at most the loss
of s plus slope(N) times the gap 1-v. The coefficient is sharp for
these numerical hypotheses, already at s = 1 and v = 1/N.
-/

noncomputable section
namespace OrderedPhases.Power.Fibers

def slope (N : ℝ) : ℝ := if 1 < N then N * Real.log N / (N-1) else 1

theorem slope_nonneg (N : ℝ) : 0 ≤ slope N := by
  unfold slope
  split
  next h =>
    exact div_nonneg (mul_nonneg (zero_le_one.trans h.le) (Real.log_nonneg h.le))
      (sub_nonneg.mpr h.le)
  exact zero_le_one

theorem slope_le {N : ℝ} (h : 1 ≤ N) : slope N ≤ N := by
  unfold slope
  split
  next hn =>
    have hp := zero_lt_one.trans hn
    rw [div_le_iff₀ (sub_pos.mpr hn)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
  exact h

theorem ratio_log {x N : ℝ} (hx : 1 ≤ x) (hn : x ≤ N) :
    Real.log x ≤ slope N * (1 - 1/x) := by
  have hp := zero_lt_one.trans_le hx
  have hN := hp.trans_le hn
  by_cases he : 1 < N
  · have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
      (sub_nonneg.mpr hn)
    have hd := Real.log_le_sub_one_of_pos (div_pos hp hN)
    have hsx : x/N - 1 = (x-1*N)/N := by field_simp
    rw [Real.log_div hp.ne' hN.ne', hsx,
      le_div_iff₀ hN] at hd
    have h₂ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hx)
    have hr : x*(N-1)*Real.log x ≤ N*(x-1)*Real.log N := by linarith only [h₁, h₂]
    have hs : 0 < N-1 := sub_pos.mpr he
    rw [slope, ite_eq_left he]
    field_simp
    linarith only [hr]
  have hh : x = 1 := le_antisymm (hn.trans (le_of_not_gt he)) hx
  simp [hh]

theorem comparison {v s N : ℝ} (hv : 0 < v) (hvs : v ≤ s) (hs : s ≤ 1)
    (hn : s ≤ N*v) : loss v ≤ loss s + slope N * (1-v) := by
  have hp := hv.trans_le hvs
  have hr := ratio_log (show 1 ≤ s/v by rwa [one_le_div hv]) ((div_le_iff₀ hv).mpr hn)
  rw [Real.log_div hp.ne' hv.ne', one_div, inv_div] at hr
  have he : v ≤ v/s := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hv.le hs)
  have h := hr.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (slope_nonneg _))
  unfold loss
  linarith

theorem slope_eq {N : ℝ} (hN : 1 < N) :
    loss (1/N) = loss 1 + slope N * (1-1/N) := by
  have hp := zero_lt_one.trans hN
  have hs := sub_pos.mpr hN
  rw [loss, loss, Real.log_div one_ne_zero hp.ne', Real.log_one, slope, ite_eq_left hN]
  field_simp
  ring

end OrderedPhases.Power.Fibers
