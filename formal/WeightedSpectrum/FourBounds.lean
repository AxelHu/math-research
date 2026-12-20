import WeightedSpectrum.FourMarked

/-! Explicit inequalities in natural logarithms. The estimate on the
neutral probability uses only log x ≤ x-1 and rational arithmetic. -/

noncomputable section
namespace WeightedSpectrum.Four.Example

theorem log_two_lower : (7:ℝ)/12 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/4 by norm_num)
  have g := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2/3 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h
  rw [Real.log_div (by norm_num) (by norm_num)] at g
  push_cast at h
  linarith

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem neutral_loss :
    (m : ℝ) * (-Real.log (pM/2)) ≤ (3*(m : ℝ)+12) * Real.log 2 := by
  let v := 1 - 6/(m:ℝ)
  have hv : 0 < v := by norm_num [v, m_val]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at h
  have he : pM/2 = v / 2^3 := by unfold pM v; ring
  rw [he, Real.log_div hv.ne' (by positivity), Real.log_pow]
  have hbound : m * ((v:ℝ)⁻¹-1) ≤ 7 := by norm_num [v, m_val]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m), hbound, log_two_lower]

theorem high_loss : -Real.log pH = 109 * Real.log 2 := by
  rw [pH, Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
  push_cast
  ring

theorem low_loss : -Real.log pL ≤ Real.log 2 := by
  have h := Real.log_le_log (show (0:ℝ)<1/2 by norm_num)
    (show (1:ℝ)/2 ≤ pL by norm_num [pL, pH, pM, m_val])
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
  linarith

def T : ℝ := H.code.meanTime L.code
def E : ℝ := ((m:ℝ)+20)*Real.log 2
def U : ℝ := (3*(m:ℝ)+107/2)*Real.log 2

theorem cost_bound : H.code.meanCost L.code ≤ U := by
  rw [Code.meanCost, H.cost, L.cost]
  change 3/8 * ((m:ℝ)*(-Real.log (pM/2)) - Real.log pH) +
    5/8 * ((m:ℝ)*(-Real.log (pM/2)) - Real.log pL) ≤ U
  unfold U
  linarith only [neutral_loss, high_loss, low_loss]

theorem time_value : T = ((m:ℝ)+12)*Real.log 2 + Real.log model.a/4 := by
  rw [T, Code.meanTime, H.time, L.time]
  change 3/8 * ((m:ℝ)*Real.log 2 + Real.log model.b - Real.log model.a) +
    5/8 * ((m:ℝ)*Real.log 2 + Real.log model.a - Real.log (↑(1:ℕ):ℝ)) = _
  rw [model.b_eq, Real.log_pow, Nat.cast_one, Real.log_one,
    show model.k = 32 by rfl]
  push_cast
  ring

theorem time_lower : ((m:ℝ)+79/4)*Real.log 2 < T := by
  have h := Real.log_lt_log (show (0:ℝ)<2^31 by positivity)
    (show (2:ℝ)^31 < model.a by norm_num [model])
  rw [Real.log_pow] at h
  push_cast at h
  rw [time_value]
  linarith only [h]

theorem time_upper : T ≤ E := by
  have h := Real.log_lt_log model.a_pos model.a_lt
  rw [model.b_eq, Real.log_pow, show model.k = 32 by rfl] at h
  push_cast at h
  rw [time_value,E]
  linarith only [h]

theorem time_pos : 0 < T := by
  have hp := log_two_pos
  exact lt_trans (by positivity) time_lower

theorem numerical_gap :
    7/8 + 1/2^24 < 1 - (1/16) * (U-E) / T := by
  rw [lt_sub_iff_add_lt', ← lt_sub_iff_add_lt, div_lt_iff₀ time_pos]
  have h := time_lower
  unfold U E
  rw [m_val] at h ⊢
  push_cast at h ⊢
  linarith only [h, log_two_pos]

theorem all_length_bound {n : ℕ} (hn : 0 < n) :
    7/8 + 1/2^24 < model.strong law n :=
  numerical_gap.trans_le (H.code.all_lengths L.code (Nat.succ_pos _)
    (count_pos H) (count_pos L) (log_count H) (log_count L)
    time_pos time_upper cost_bound hn)

end WeightedSpectrum.Four.Example
