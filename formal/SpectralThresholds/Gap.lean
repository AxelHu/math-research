import SpectralThresholds.Orbit

/-! Dyadic separation, including the constant and the transition
between successive powers of two. -/
noncomputable section
namespace SpectralThresholds

theorem dyadic_gap {L D : ℝ} {R : ℕ → ℝ} {J : ℕ} (hL : 0 < L)
    (hD : 0 ≤ D) (hsmall : 2 * (2:ℝ)^J * L^2 * D ≤ 1)
    (htail : ∀ j ≥ J, 32 * (2:ℝ)^j * L^2 * R j ≤ 1)
    (hdisp : ∀ j ≥ J, D ≤ 2^j * (L*D)^2 + 4*R j) :
    D = 0 := by
  by_contra hne
  have hd : 0 < D := lt_of_le_of_ne hD (Ne.symm hne)
  let z := 2 * (2:ℝ)^J * L^2 * D
  have hz : 0 < z := by unfold z; positivity
  have hz' : 1 ≤ 1/z := (le_div_iff₀ hz).mpr (by rw [one_mul]; exact hsmall)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hz' (show (1 : ℝ) < 2 by norm_num)
  have hn₁ := (le_div_iff₀ hz).mp hn
  have hn₂ := (div_lt_iff₀ hz).mp hn'
  have he : 2 * (2:ℝ)^(J+n) * L^2 * D ≤ 1 := by
    rw [pow_add]
    unfold z at hn₁
    linarith only [hn₁]
  have hb : 1 < 4 * (2:ℝ)^(J+n) * L^2 * D := by
    rw [pow_add]
    rw [pow_succ] at hn₂
    unfold z at hn₂
    linarith only [hn₂]
  have hl : D ≤ 8*R (J+n) := by
    linarith only [mul_le_mul_of_nonneg_right he hD, hdisp (J+n) (Nat.le_add_right _ _)]
  have hf := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 4 * (2:ℝ)^(J+n) * L^2 by positivity)
  linarith only [hf, hb, htail (J+n) (Nat.le_add_right _ _)]

end SpectralThresholds
