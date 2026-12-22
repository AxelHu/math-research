import EntropySubgroups.Packing

/-! An absolute power saving, and an exponential saving for bounded doubling. -/

noncomputable section
open Finset Real
namespace EntropySubgroups

theorem exponential_loss {K d b : ℝ} (hk : K ≤ b) (hd : 0 ≤ d) :
    loss K d ≤ 6 * exp (2*b + 4 - d / exp (6400*(1+b)) / 4) := by
  apply (min_le_right _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 6)
  apply exp_le_exp.mpr
  have h := div_le_div_of_nonneg_left hd (exp_pos (6400*(1+K)))
    (exp_le_exp.mpr (show 6400*(1+K) ≤ 6400*(1+b) by linarith))
  linarith only [hk, h]

theorem power_saving {K d : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ d) :
    (1+d) * loss K d ^ 3202 ≤ 24 * exp 6404 := by
  have hpos : 0 ≤ 1+d := by positivity
  let L := d / exp (6400*(1+K)) / 4
  have he : 1 ≤ exp (6400*(1+K)) := one_le_exp_iff.mpr (by linarith)
  have hu : 1+d ≤ 4 * exp (6400*(1+K)) * exp L := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp L)
      (show 0 ≤ 4 * exp (6400*(1+K)) by positivity)
    have heq : 4 * exp (6400*(1+K)) * L = d := by unfold L; field_simp
    linarith only [he, h, heq]
  have h₁ : loss K d ≤ exp (-(2*K)) := min_le_left _ _
  have h₂ : loss K d ≤ 6 * exp (2*K + 4 - L) := min_le_right _ _
  have h₃ := pow_le_pow_left₀ (loss_nonneg K d) h₁ 3201
  rw [← Real.exp_nat_mul] at h₃
  calc
    _ ≤ (4 * exp (6400*(1+K)) * exp L) *
        (exp ((3201:ℕ) * (-(2*K))) * (6 * exp (2*K + 4 - L))) := by
      rw [show (3202:ℕ) = 3201+1 by rfl, pow_succ]
      exact mul_le_mul hu (mul_le_mul h₃ h₂ (loss_nonneg _ _) (exp_pos _).le)
        (mul_nonneg (pow_nonneg (loss_nonneg _ _) _) (loss_nonneg _ _)) (hpos.trans hu)
    _ = 24 * exp (6400*(1+K) + L + 3201 * (-(2*K)) + (2*K + 4 - L)) := by
      push_cast
      simp only [exp_add]
      ring
    _ = 24 * exp 6404 := by congr 2; ring

theorem loss_power_bound {K d : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ d) :
    loss K d ≤ exp (3 - log (1+d) / 3202) := by
  have h := power_saving hk hd
  rcases (loss_nonneg K d).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (exp_pos _).le
  have hc : 0 < 1+d := by positivity
  have hl := log_le_log (mul_pos hc (pow_pos hp _)) h
  rw [log_mul hc.ne' (pow_pos hp _).ne', log_pow, log_mul (by norm_num) (exp_pos _).ne',
    log_exp] at hl
  rw [← log_le_iff_le_exp hp]
  push_cast at hl
  linarith only [hl, log_le_sub_one_of_pos (show (0:ℝ) < 24 by norm_num)]

end EntropySubgroups
