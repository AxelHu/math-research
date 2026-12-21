import CutOverlaps.Gibbs
import CutOverlaps.Thresholds

/-! A single predictor works at every split. On a positive test
it assigns probability 3/4 to the less likely child. Its true-hit
price is at most 1/2 bit and the false-hit price is two bits. -/

noncomputable section
namespace CutOverlaps.Decision

theorem half_le_log : (1/2:ℝ) ≤ Real.log 2 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at a
  linarith

theorem bits_half : bits (1/2) = 1 := by
  rw [bits,one_div,Real.log_inv,neg_neg,div_self log_two_pos.ne']

theorem bits_hit : bits (3/4) ≤ 1/2 := by
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ ≤ (3/4:ℝ)*(3/4))
  rw [Real.log_inv,Real.log_mul (by norm_num) (by norm_num)] at a
  exact (div_le_iff₀ log_two_pos).mpr (by linarith only [a])

theorem bits_miss : bits (1/4) = 2 := by
  rw [show (1:ℝ)/4 = (2*2)⁻¹ by norm_num,bits,Real.log_inv,
    Real.log_mul (by norm_num) (by norm_num),neg_neg]
  exact (div_eq_iff log_two_pos.ne').mpr (by ring)

variable {m z r : ℝ}

theorem half_gain (hz : 0 < z) (small : 2*z ≤ m) : 1 ≤ bits z - bits m := by
  have h := Real.log_le_log (by positivity : 0 < 2*z) small
  rw [Real.log_mul (by norm_num) hz.ne'] at h
  rw [bits,bits,←sub_div]
  exact (le_div_iff₀ log_two_pos).mpr (by linarith only [h])

theorem remainder_price (hz : 0 ≤ z) (hr : 0 ≤ r) (sum : z+r = m) :
    r * (bits r - bits m) ≤ 2*z := by
  have h := gibbs_atom hr (show r ≤ m by linarith only [hz,sum]) zero_le_one
    (fun _ => zero_lt_one)
  rw [show bits 1 = 0 by simp [bits],mul_zero,zero_add,mul_one] at h
  exact h.trans ((div_le_iff₀ log_two_pos).mpr (by
    linarith only [sum,mul_le_mul_of_nonneg_left half_le_log hz]))

theorem binary_price (hz : 0 < z) (small : 2*z ≤ m) (hr : 0 ≤ r) (sum : z+r = m) :
    z * (bits z - bits m) + r * (bits r - bits m) ≤ 3*z*(bits z - bits m) := by
  have a := remainder_price hz.le hr sum
  have b := mul_le_mul_of_nonneg_left (half_gain hz small) hz.le
  linarith only [a,b]

theorem threshold {k N : ℕ} (hk : 0 < k) :
    1 + 2*(N:ℝ) ≤ bits (wordFloor k N / 2) := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
    (Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk))
  rw [wordFloor,bits,Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp]
  exact (le_div_iff₀ log_two_pos).mpr (by linarith only [h])

end CutOverlaps.Decision
