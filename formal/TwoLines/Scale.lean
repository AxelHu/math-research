import TwoLines.Digits
import TwoLines.Parameters

/-!
# The two logarithmic exponents

The numerical comparisons use integer powers before taking logarithms.
-/

namespace TwoLines

noncomputable section

def lower (N : ℕ) := Real.log (radix N) / Real.log (2250 * (N : ℝ))

def upper (N : ℕ) := Real.log (radix N) / Real.log (250 * (N : ℝ))

variable (N : ℕ) [NeZero N]

theorem one_lt_radix : 1 < radix N := by linarith [radix_ge_two N]

theorem one_lt_expand : 1 < 2250 * (N : ℝ) := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  linarith

theorem one_lt_outer : 1 < 250 * (N : ℝ) := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  linarith

theorem lower_pos : 0 < lower N :=
  div_pos (Real.log_pos (one_lt_radix N)) (Real.log_pos (one_lt_expand N))

theorem upper_pos : 0 < upper N :=
  div_pos (Real.log_pos (one_lt_radix N)) (Real.log_pos (one_lt_outer N))

theorem upper_lt_one : upper N < 1 := by
  rw [upper, div_lt_one (Real.log_pos (one_lt_outer N))]
  apply Real.log_lt_log (radix_pos N)
  unfold radix
  linarith [one_lt_outer N]

theorem expand_lower : (2250 * (N : ℝ)) ^ lower N = radix N := by
  have h := one_lt_expand N
  rw [Real.rpow_def_of_pos (zero_lt_one.trans h), lower,
      mul_div_cancel₀ _ (Real.log_pos h).ne', Real.exp_log (radix_pos N)]

theorem outer_upper : (250 * (N : ℝ)) ^ upper N = radix N := by
  have h := one_lt_outer N
  rw [Real.rpow_def_of_pos (zero_lt_one.trans h), upper,
      mul_div_cancel₀ _ (Real.log_pos h).ne', Real.exp_log (radix_pos N)]

theorem expand_eps : 2250 * (N : ℝ) * (4/9 * eps N) = 1 := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold eps
  field_simp
  ring

theorem outer_eps : 250 * (N : ℝ) * (4 * eps N) = 1 := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold eps
  field_simp
  ring

theorem half_lt_lower (hN : 563 ≤ N) : 1/2 < lower N := by
  have h : 563 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 2250 * (N : ℝ) < radix N ^ 2 := by
    unfold radix
    nlinarith
  have hl := Real.log_lt_log (zero_lt_one.trans (one_lt_expand N)) hp
  rw [Real.log_pow] at hl
  rw [lower, lt_div_iff₀ (Real.log_pos (one_lt_expand N))]
  norm_num at hl
  linarith

theorem lower_1024 : 13/25 < lower 1024 := by
  have hp : (2250 * (1024 : ℝ)) ^ 13 < radix 1024 ^ 25 := by
    norm_num [radix]
  have hl := Real.log_lt_log (by norm_num) hp
  rw [Real.log_pow, Real.log_pow] at hl
  rw [lower, lt_div_iff₀ (Real.log_pos (one_lt_expand 1024))]
  norm_num at hl ⊢
  linarith

theorem upper_1024 : upper 1024 < 5/8 := by
  have hp : radix 1024 ^ 8 < (250 * (1024 : ℝ)) ^ 5 := by
    norm_num [radix]
  have hl := Real.log_lt_log (pow_pos (radix_pos _) _) hp
  rw [Real.log_pow, Real.log_pow] at hl
  rw [upper, div_lt_iff₀ (Real.log_pos (one_lt_outer 1024))]
  norm_num at hl ⊢
  linarith

end
end TwoLines
