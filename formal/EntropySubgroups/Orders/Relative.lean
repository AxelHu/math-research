import EntropySubgroups.Rates

/-! Relative error at the natural size of a single entropy increment. -/

noncomputable section
open Real
namespace EntropySubgroups

def incrementLoss (d : ℝ) : ℝ := 12 * exp (7 - d / exp 12800 / 4)

theorem relative_error {K d δ : ℝ} (hk : 0 ≤ K) (hb : K ≤ 1)
    (hδ : δ ≤ 1) : 2 * loss K (d-δ/2) ≤ incrementLoss d := by
  have h₀ : 1 ≤ exp 12800 := one_le_exp_iff.mpr (by norm_num)
  have he : δ / exp 12800 ≤ 1 := (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  unfold incrementLoss
  rcases le_total 0 (d-δ/2) with hd | hd
  · have h := exponential_loss hb hd
    rw [show (6400:ℝ)*(1+1) = 12800 by norm_num] at h
    have hx : 2*1 + 4 - (d-δ/2) / exp 12800 / 4 ≤ 7 - d / exp 12800 / 4 := by
      rw [sub_div, div_right_comm δ]
      linarith only [he]
    linarith only [h, exp_le_exp.mpr hx]
  · have hx : d / exp 12800 ≤ 1 :=
      (div_le_iff₀ (exp_pos _)).mpr (by linarith only [hd, hδ, h₀])
    have h : 1 ≤ exp (7 - d / exp 12800 / 4) :=
      one_le_exp_iff.mpr (by linarith only [hx])
    linarith only [h, loss_le_one hk (d-δ/2)]

theorem entropy_step {x δ K d : ℝ} (hx : 1 ≤ x)
    (hk : 0 ≤ K) (hb : K ≤ (x+1)*δ)
    (hs : (1+1/x) * exp (-(2*δ)) ≤ 1 + loss K (d-δ/2) * (1/x)) :
    (log (1+1/x)/2) * (1-incrementLoss d) ≤ δ := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hq : 1 ≤ 1+1/x := le_add_of_nonneg_right (by positivity)
  have hl := log_nonneg hq
  have h₁ : log (1+1/x) ≤ 1/x := by
    simpa only [add_sub_cancel_left] using
      log_le_sub_one_of_pos (zero_lt_one.trans_le hq)
  rcases le_total (log (1+1/x)/2) δ with ht | ht
  · apply le_trans _ ht
    exact mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (show 0 ≤ incrementLoss d by unfold incrementLoss; positivity))
  have hδ' : δ ≤ 1 := by
    have h : 1/x ≤ 1 := by rw [div_le_iff₀ hp]; simpa
    linarith
  have hkb : K ≤ 1 := by
    apply hb.trans
    have hδx : δ ≤ 1 / x / 2 := ht.trans (by linarith only [h₁])
    have hu : (x+1) * (1/x/2) ≤ 1 := by field_simp; linarith
    exact (mul_le_mul_of_nonneg_left hδx (by positivity)).trans hu
  have h₂ : 1/x ≤ 2*log (1+1/x) := by
    have he := Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans_le hq)
    have hlb : 1/x ≤ 2*(1-(1+1/x)⁻¹) := by field_simp; linarith
    linarith only [he, hlb]
  have ha := mul_pos (zero_lt_one.trans_le hq) (exp_pos (-(2*δ)))
  have hlog := (log_le_log ha hs).trans (log_le_sub_one_of_pos (ha.trans_le hs))
  rw [log_mul (zero_lt_one.trans_le hq).ne' (exp_pos _).ne', log_exp] at hlog
  have hcost := relative_error (d := d) hk hkb hδ'
  linarith only [hlog, mul_le_mul_of_nonneg_left h₂ (loss_nonneg K (d-δ/2)),
    mul_le_mul_of_nonneg_right hcost hl]

end EntropySubgroups
