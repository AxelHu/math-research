import TwoLines.Lift

/-!
# Comparing the multipliers on the two branches

In the exponential coordinate, the nonlinear branch has derivative
smaller than ε near the negative level and larger than ε near the
positive one. The chart factors cancel around each closed orbit.
-/

namespace TwoLines

noncomputable section

variable {N : ℕ} [NeZero N]

theorem df_in_chart (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    df i z = H z * dT i (H z) / H (f i z) := by
  rw [df, H_f i hz]

theorem df_at_fixed (i : Letter N) {z : ℂ} (hz : z ∈ box) (he : f i z = z) :
    df i z = dT i (H z) := by
  rw [df_in_chart i hz, he, mul_comm, mul_div_cancel_right₀ _ (H_ne_zero z)]

theorem df_at_cycle (i j : Letter N) {z : ℂ} (hz : z ∈ box)
    (he : f i (f j z) = z) :
    df i (f j z) * df j z = dT i (H (f j z)) * dT j (H z) := by
  rw [df_in_chart i (f_mem_box j hz), df_in_chart j hz, he]
  have h₀ := H_ne_zero z
  have h₁ := H_ne_zero (f j z)
  field_simp

theorem dT_positive_letter (N : ℕ) [NeZero N] (w : ℂ) :
    dT (plus N) w = eps N := by
  simp [dT, denom, coeff, plus]

private theorem denom_close (j : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    ‖denom (minus N) (T j w) - (↑(1 - p j / 16 : ℝ) : ℂ)‖ ≤ eps N := by
  have hc : coeff (minus N) = 1/16 := by simp [coeff, minus]
  have h : denom (minus N) (T j w) - (↑(1 - p j / 16 : ℝ) : ℂ) =
      -(T j w - (p j : ℂ)) / 16 := by
    rw [denom, hc]
    push_cast
    ring
  rw [h, norm_div, norm_neg]
  norm_num
  linarith [T_sub_p_le j hw]

theorem denom_at_negative (N : ℕ) [NeZero N] {w : ℂ} (hw : ‖w‖ ≤ 8) :
    1 < ‖denom (minus N) (T (minus N) w)‖ := by
  have h := denom_close (minus N) hw
  have t := norm_sub_norm_le (↑(1 - p (minus N) / 16 : ℝ) : ℂ)
    (denom (minus N) (T (minus N) w))
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at t
  have hp : p (minus N) = -1 := by simp [p, sign, minus]
  rw [hp] at h t
  norm_num at h t ⊢
  linarith [eps_le N]

theorem denom_at_positive (N : ℕ) [NeZero N] {w : ℂ} (hw : ‖w‖ ≤ 8) :
    ‖denom (minus N) (T (plus N) w)‖ < 1 := by
  have h := denom_close (plus N) hw
  have t := norm_sub_norm_le (denom (minus N) (T (plus N) w))
    (↑(1 - p (plus N) / 16 : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at t
  have hp : p (plus N) = 1 := by simp [p, sign, plus]
  rw [hp] at h t
  norm_num at h t ⊢
  linarith [eps_le N]

theorem unequal_multipliers (N : ℕ) [NeZero N] {x y z : ℂ}
    (hx : x ∈ box) (hy : y ∈ box) (hz : z ∈ box)
    (hn : f (minus N) x = x) (hp : f (plus N) y = y)
    (hm : f (minus N) (f (plus N) z) = z) :
    ‖df (minus N) x‖ * ‖df (plus N) y‖ <
      ‖df (minus N) (f (plus N) z)‖ * ‖df (plus N) z‖ := by
  have h₁ := denom_at_negative N (H_norm_box hx).le
  rw [← H_f _ hx, hn] at h₁
  have h₂ := denom_at_positive N (H_norm_box hz).le
  rw [← H_f _ hz] at h₂
  have h₃ := denom_norm_pos (minus N)
    (H_norm_box (f_mem_box (plus N) hz)).le
  rw [df_at_fixed _ hx hn, df_at_fixed _ hy hp, ← norm_mul
    (df (minus N) (f (plus N) z)), df_at_cycle _ _ hz hm, norm_mul,
    dT_positive_letter, dT_positive_letter, norm_eps]
  apply mul_lt_mul_of_pos_right _ (eps_pos N)
  rw [dT, dT, norm_div, norm_div, norm_pow, norm_pow, norm_eps]
  exact div_lt_div_of_pos_left (eps_pos N) (pow_pos h₃ 2)
    (pow_lt_pow_left₀ (lt_trans h₂ h₁) h₃.le (by decide))

end
end TwoLines
