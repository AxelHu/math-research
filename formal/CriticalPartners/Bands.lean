import CriticalPartners.Limits
import Mathlib.Analysis.PSeries

/-! Scalar summation of the four frequency-band errors. No geometric or
Fourier estimate is assumed beyond the displayed upper bound. -/

noncomputable section

namespace CriticalPartners

open Filter Real
open scoped Topology

theorem dyadic_decay {x g n : ℝ} (hn : 1 ≤ n) (hl : log n ≤ g * log 2)
    (hx : x ≤ -4 * g) : (2 : ℝ) ^ x ≤ 1 / n ^ 4 := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have h₂ : (0 : ℝ) < 2 := by norm_num
  rw [← log_le_log_iff (rpow_pos_of_pos h₂ x) (by positivity : 0 < 1 / n ^ 4),
      log_rpow h₂, one_div, log_inv, log_pow]
  norm_num
  linarith only [hl, mul_le_mul_of_nonneg_right hx (log_pos (by norm_num : (1 : ℝ) < 2)).le]

def envelope (n h g c a w : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(c * n)) + 1 / n ^ 9 * 2 ^ (-h) +
    n ^ 2 * 2 ^ (g - a / 2) + exp (-w)

theorem weighted_point {n h g c a w : ℝ} (hn : 1 ≤ n) (hg : 0 ≤ g)
    (hl : log n ≤ g * log 2) (hh : h ≤ g) (hc : 5 * g ≤ c * n)
    (ha : 12 * g ≤ a) (hw : 12 * g ≤ w) :
    (2 : ℝ) ^ h * envelope n h g c a w ≤ 4 * (1 / n ^ 2) := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hfour : 1 / n ^ 4 ≤ 1 / n ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn (by norm_num))
  have h₁ : (2 : ℝ) ^ h * 2 ^ (-(c * n)) ≤ 1 / n ^ 2 := by
    rw [← rpow_add h₂]
    exact (dyadic_decay hn hl (by linarith)).trans hfour
  have h₃ : (2 : ℝ) ^ h * (1 / n ^ 9 * 2 ^ (-h)) ≤ 1 / n ^ 2 := by
    rw [mul_left_comm, ← rpow_add h₂, add_neg_cancel, rpow_zero, mul_one]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn (by norm_num))
  have h₄ : (2 : ℝ) ^ h * (n ^ 2 * 2 ^ (g - a / 2)) ≤ 1 / n ^ 2 := by
    rw [mul_left_comm, ← rpow_add h₂]
    have hdec := dyadic_decay (x := h + (g - a / 2)) hn hl (by linarith)
    apply (mul_le_mul_of_nonneg_left hdec (sq_nonneg n)).trans
    exact le_of_eq (by field_simp)
  have h₅ : (2 : ℝ) ^ h * exp (-w) ≤ 1 / n ^ 2 := by
    have he : exp (-w) ≤ (2 : ℝ) ^ (-w) := by
      rw [rpow_def_of_pos h₂, exp_le_exp]
      have hₗ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos h₂]
      linarith only [mul_le_mul_of_nonneg_right hₗ (show 0 ≤ w by linarith)]
    apply (mul_le_mul_of_nonneg_left he (rpow_pos_of_pos h₂ h).le).trans
    rw [← rpow_add h₂]
    exact (dyadic_decay hn hl (by linarith)).trans hfour
  unfold envelope
  linarith only [h₁, h₃, h₄, h₅]

/-- The integer powers here majorize the n^(3/2) loss. The four terms are
the exponential term, the discarded first mass, the retained cells and
the tails discarded from the second factor. -/
theorem weighted_bands {g h b : ℕ → ℝ} (hg : SourceBudget g)
    (hh : ∀ᶠ n in atTop, h n ≤ g n)
    {δ c K : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hK : 0 ≤ K) {D : ℕ} (hD : 0 < D)
    (hb : ∀ᶠ n : ℕ in atTop, |b n| ≤ K * envelope n (h n) (g n) c
      (deviation δ (ratio g) n) (deviation δ (ratio g) n ^ 2 / (16 * ((n : ℝ) * D)))) :
    Summable (fun n => (2 : ℝ) ^ (h n) * b n) := by
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (4 * K))
  have hbgt := eventual_budget hg.ratio_limit hg.ratio_relation hg.cost hδ
    (le_refl (0 : ℝ)) hD 12
  filter_upwards [hbgt, hh, hb, hg.cost, eventually_ge_atTop 2,
    hg.sublinear.eventually_lt_const (show 0 < c/5 by positivity)] with n hd hn hb' he hn₂ hcin
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₀ : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn₁
  have hlog : log n ≤ g n * log 2 := by
    have h₁ : 1 ≤ log n / log 2 := by
      rw [one_le_div (log_pos (by norm_num : (1 : ℝ) < 2))]
      exact log_le_log (by norm_num) (by exact_mod_cast hn₂)
    rw [← div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
    nlinarith
  have hscale : 5 * g n ≤ c * n := by
    rw [div_lt_iff₀ h₀] at hcin
    linarith
  have hw := weighted_point hn₁ (hg.pos n hd.1).le hlog hn hscale hd.2.2.1 hd.2.2.2.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)]
  apply (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ (2 : ℝ) ^ (h n))).trans
  rw [mul_left_comm]
  linarith only [mul_le_mul_of_nonneg_left hw hK]

end CriticalPartners
