import AtomicProfiles.Target
import AtomicProfiles.Budget

/-! Charging one sparse block against its optimal Hamming weight. -/

noncomputable section
namespace AtomicProfiles
open Real

lemma bits_toll {n k : ℕ} {a : ℝ} (hk : 0 < k) (hn : 0 < n) (ha : 0 < a) :
    bits n k ≤ 2 * k * toll n a + a^2 / n := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have h := log_le_sub_one_of_pos (show 0 < a^2 / n / k by positivity)
  rw [log_div (by positivity) hK.ne', log_div (by positivity) hN.ne', log_pow,
    Nat.cast_ofNat] at h
  have hh := mul_le_mul_of_nonneg_left h hK.le
  rw [mul_sub _ _ 1, mul_div_cancel₀ _ hK.ne'] at hh
  rw [bits, toll, log_div hN.ne' hK.ne', log_div hN.ne' ha.ne']
  linarith only [hh,hK]

theorem single_charge {Φ : ℝ → ℝ} {D a : ℝ} {n k : ℕ} (h : Doubling Φ D)
    (ha : 1 ≤ a) (hn : 0 < n) (hk : k ≤ n) (hb : bits n k ≤ 8*a) :
    Φ (8*a) * bits n k ≤
      Φ (8*a) * spare a n + 32 * a * D^3 * (weight Φ n * k) := by
  have hD := zero_le_one.trans h.ratio
  have hw := weight_nonneg h n
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := h.nonneg (8*a)
  rcases Nat.eq_zero_or_pos k with rfl|hK
  · have hs := spare_nonneg (a := a) hN.le
    simp only [bits_zero, Nat.cast_zero, mul_zero, add_zero]
    exact mul_nonneg ht hs
  rcases le_total (n:ℝ) a with hna|han
  · rw [spare_small hN hna]
    exact (mul_le_mul_of_nonneg_left (bits_le hk) ht).trans
      (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans ha)) (pow_nonneg hD 3))
        (mul_nonneg hw (Nat.cast_nonneg k))))
  · rw [spare_large (zero_lt_one.trans_le ha) han]
    have h₁ := toll_weight h ha han ((toll_upper ha hK hk).trans hb)
    have h₂ := mul_le_mul_of_nonneg_left (bits_toll hK hn (zero_lt_one.trans_le ha)) ht
    linarith only [h₂, mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end AtomicProfiles
