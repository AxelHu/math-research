import TwoLines.Defs

/-!
# Signs, scales and the distance between centres
-/

namespace TwoLines

noncomputable section

theorem eps_pos (N : ℕ) [NeZero N] : 0 < eps N := by
  have h : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold eps
  positivity

theorem eps_le (N : ℕ) [NeZero N] : eps N ≤ 1/1000 := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

variable {N : ℕ}

theorem sign_cases (i : Letter N) : sign i = 1 ∨ sign i = -1 := by
  unfold sign
  split <;> simp

@[simp] theorem abs_sign (i : Letter N) : |sign i| = 1 := by
  rcases sign_cases i with h | h <;> simp [h]

@[simp] theorem norm_sign (i : Letter N) : ‖(sign i : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sign]

@[simp] theorem sign_mul_self (i : Letter N) : sign i * sign i = 1 := by
  rcases sign_cases i with h | h <;> simp [h]

theorem sign_mul_p (i : Letter N) :
    sign i * p i = 1 + (i.2.val : ℝ) / (10 * N) := by
  rw [p, ← mul_assoc, sign_mul_self, one_mul]

theorem one_le_abs_p (i : Letter N) : 1 ≤ |p i| := by
  rw [p, abs_mul, abs_sign, one_mul]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_abs_self _)

theorem sign_mul_p_sub_one_le (i : Letter N) : |sign i * p i - 1| ≤ 1/10 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.2.isLt
  have h : (i.2.val : ℝ) < N := by exact_mod_cast i.2.isLt
  rw [sign_mul_p, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * N)).mpr
  linarith

theorem abs_coeff_le (i : Letter N) : |coeff i| ≤ 1/16 := by
  unfold coeff
  split <;> norm_num

@[simp] theorem T_plus (N : ℕ) [NeZero N] (w : ℂ) :
    T (plus N) w = 1 + eps N * w := by
  simp [T, p, sign, denom, coeff, plus]

@[simp] theorem T_minus (N : ℕ) [NeZero N] (w : ℂ) :
    T (minus N) w = -1 + eps N * w / (1 - w / 16) := by
  simp [T, p, sign, denom, coeff, minus, div_eq_mul_inv, mul_comm]

private theorem one_le_index_gap {a b : ℕ} (hne : a ≠ b) :
    1 ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hl : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith : (1 : ℝ) ≤ -((a : ℝ) - b)) (neg_le_abs _)
  · have hl : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (le_abs_self _)

theorem p_separation {i j : Letter N} (hne : i ≠ j) :
    100 * eps N ≤ |p i - p j| := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.2.isLt
  rw [show 100 * eps N = 1 / (10 * (N : ℝ)) by unfold eps; ring]
  by_cases h : i.1 = j.1
  · have hval : i.2.val ≠ j.2.val := fun hv => hne (Prod.ext h (Fin.ext hv))
    have hsign : sign i = sign j := by simp [sign, h]
    rw [p, p, hsign, ← mul_sub, add_sub_add_left_eq_sub, ← sub_div,
        abs_mul, abs_sign, one_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 * N)]
    exact div_le_div_of_nonneg_right (one_le_index_gap hval) (by positivity)
  · have hsign : sign j = -sign i := by
      unfold sign
      cases hi : i.1 <;> cases hj : j.1 <;> simp_all
    have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.2.isLt
    have h0 : 1 / (10 * (N : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 * N)]
      linarith
    rw [p, p, hsign, neg_mul, sub_neg_eq_add, ← mul_add, abs_mul, abs_sign, one_mul]
    apply h0.trans
    apply le_trans _ (le_abs_self _)
    linarith [show 0 ≤ (i.2.val : ℝ) / (10 * N) by positivity,
      show 0 ≤ (j.2.val : ℝ) / (10 * N) by positivity]

end
end TwoLines
