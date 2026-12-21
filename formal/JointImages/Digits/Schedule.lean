import JointImages.Digits.Growth

/-!
# Rounding the number of copies at every scale

The exponential margin absorbs both one lost copy and the fixed separation
constant of the seed. It is essential that the resulting conclusion holds
eventually on the full sequence, not just on a subsequence.
-/

open Filter Real
noncomputable section
namespace JointImages.Digits

theorem round_copies {N θ : ℝ} (hN : 2 ≤ N) (hθ : 0 < θ) (hθ' : θ < 1)
    (n : ℕ) :
    ∃ l : ℕ, (l : ℝ) ≤ n ∧ N ^ l ≤ (2 : ℝ) ^ ((1 - θ) * n) ∧
      (2 : ℝ) ^ ((1 - θ) * n) ≤ N ^ l * N := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hN0 : 0 < N := by linarith
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) hN
  have hp : 0 < log N := by linarith
  let z := (1 - θ) * n * log 2 / log N
  have hz : 0 ≤ z := by
    unfold z
    have h : 0 ≤ 1 - θ := by linarith
    positivity
  let l := ⌊z⌋₊
  have hl : (l : ℝ) * log N ≤ (1 - θ) * n * log 2 :=
    (le_div_iff₀ hp).mp (Nat.floor_le hz)
  have hr : (1 - θ) * n * log 2 < ((l : ℝ) + 1) * log N :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one z)
  refine ⟨l, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hp
    refine hl.trans ?_
    have hθn : (1 - θ) * (n : ℝ) ≤ n := by nlinarith
    exact (mul_le_mul_of_nonneg_right hθn h2.le).trans (mul_le_mul_of_nonneg_left hlog hn)
  · rw [le_rpow_iff_log_le (by positivity) (by norm_num), log_pow]
    exact hl
  · rw [rpow_le_iff_le_log (by norm_num) (by positivity), log_mul (by positivity) hN0.ne',
      log_pow]
    linarith

theorem copy_schedule {N θ κ : ℝ} (hN : 2 ≤ N) (hθ : 0 < θ) (hθ' : θ < 1)
    (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∃ l : ℕ,
      ((2 : ℝ) ^ n)⁻¹ * ((l : ℝ) + 1) * N ^ l ≤ κ ∧
      2 * (2 : ℝ) ^ ((1 - 2 * θ) * n) ≤ N ^ l ∧
      (N ^ (1 + θ)) ^ l ≤ (2 : ℝ) ^ n := by
  have hN0 : 0 < N := by linarith
  have h2 : (0 : ℝ) < 2 := by norm_num
  have ht : (1 : ℝ) < (2 : ℝ) ^ θ := one_lt_rpow (by norm_num) hθ
  filter_upwards [exponential_margin 1 ht 1 (by norm_num) hκ,
    exponential_margin 0 ht (2 * N) (by positivity) (by norm_num : (0 : ℝ) < 1)]
    with n hn hn'
  rw [one_mul, pow_one, ← rpow_mul_natCast h2.le] at hn
  rw [pow_zero, mul_one, one_mul, ← rpow_mul_natCast h2.le] at hn'
  obtain ⟨l, hln, hl, hr⟩ := round_copies hN hθ hθ' n
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ (κ * (2 : ℝ) ^ (θ * n)) * (2 : ℝ) ^ ((1 - θ) * n) := by gcongr; linarith
      _ = _ := by
        rw [mul_assoc, ← rpow_add h2, show θ * n + (1 - θ) * n = (n : ℝ) by ring,
          rpow_natCast, mul_comm]
  · apply le_of_mul_le_mul_right _ hN0
    calc
      _ = 2 * N * (2 : ℝ) ^ ((1 - 2 * θ) * n) := by ring
      _ ≤ (2 : ℝ) ^ (θ * n) * (2 : ℝ) ^ ((1 - 2 * θ) * n) := by gcongr
      _ = (2 : ℝ) ^ ((1 - θ) * n) := by rw [← rpow_add h2]; congr 1; ring
      _ ≤ _ := hr
  · rw [← rpow_mul_natCast hN0.le, mul_comm (1 + θ), rpow_natCast_mul hN0.le]
    refine (rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ 1 + θ)).trans ?_
    rw [← rpow_mul h2.le, ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg (sq_nonneg θ) (Nat.cast_nonneg (α := ℝ) n)]

end JointImages.Digits
