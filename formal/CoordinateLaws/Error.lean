import CoordinateLaws.RowInfinity

/-! The extraction error is little-oh of the source entropy. -/

noncomputable section

open Filter Real Topology

namespace CoordinateLaws

def rowError (J M : ℕ) : ℝ :=
  log J + log (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ))

theorem rowError_nonneg {J : ℕ} (hJ : 0 < J) (M : ℕ) : 0 ≤ rowError J M := by
  apply add_nonneg (log_nonneg (by exact_mod_cast hJ : (1 : ℝ) ≤ J))
  apply log_nonneg
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]

theorem rowError_bound (J : ℕ) {M : ℕ} (hM : 0 < M) (h : 1 ≤ log M) :
    rowError J M ≤ log J + log (2 * (1 / log 2 + 1)) + log (log M) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hlog : (Nat.log 2 M : ℝ) * log 2 ≤ log M := (log_level hM).1
  have hbin : (Nat.log 2 M : ℝ) ≤ log M / log 2 := (le_div_iff₀ h₂).mpr hlog
  have hp : 0 < log M := by linarith
  rw [rowError, add_assoc, ← log_mul (by positivity) hp.ne']
  apply add_le_add le_rfl
  apply log_le_log (by positivity)
  push_cast
  rw [show 2 * (1 / log 2 + 1) * log M = 2 * (log M / log 2 + log M) by ring]
  linarith

theorem rowError_vanish {J : ℕ} (hJ : 0 < J) :
    Tendsto (fun M : ℕ => rowError J M / log M) atTop (𝓝 0) := by
  have hlog : Tendsto (fun M : ℕ => log M) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun M : ℕ => log (log M) / log M) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  let c := log J + log (2 * (1 / log 2 + 1))
  have h₂ : Tendsto (fun M : ℕ => c / log M) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hlog).const_mul c
  have h₃ : Tendsto (fun M : ℕ => (c + log (log M)) / log M) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using h₂.add h₁
  refine squeeze_zero' ?_ ?_ h₃
  · filter_upwards [hlog.eventually (eventually_ge_atTop 0)] with M h
    exact div_nonneg (rowError_nonneg hJ _) h
  · filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with M h hM
    exact div_le_div_of_nonneg_right (rowError_bound J hM h) (by linarith)

end CoordinateLaws
