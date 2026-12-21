import CriticalPartners.Threshold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The information of a bit, in base two. -/

noncomputable section

namespace CriticalPartners

open Finset Real

def FairRange (p : ℝ) : Prop := 1/4 ≤ p ∧ p ≤ 3/4

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def info (p : ℝ) (b : Bool) : ℝ := -log (coin p b) / log 2

def fluctuation (p : ℝ) (b : Bool) : ℝ := info p b - bits p

theorem coin_total (p : ℝ) : ∑ b, coin p b = 1 := by
  rw [Fintype.sum_bool]
  simp [coin]

theorem coin_range {p : ℝ} (hp : FairRange p) (b : Bool) : FairRange (coin p b) := by
  cases b <;> simp [coin, FairRange] <;> constructor <;> linarith [hp.1, hp.2]

theorem coin_pos {p : ℝ} (hp : FairRange p) (b : Bool) : 0 < coin p b := by
  linarith [(coin_range hp b).1]

theorem info_mean (p : ℝ) : ∑ b, coin p b * info p b = bits p := by
  rw [Fintype.sum_bool]
  simp only [info, coin, bits, binEntropy, log_inv, Bool.false_eq_true, ↓reduceIte]
  ring

theorem fluctuation_mean (p : ℝ) : ∑ b, coin p b * fluctuation p b = 0 := by
  simp only [fluctuation, mul_sub, sum_sub_distrib, ← sum_mul, info_mean, coin_total,
    one_mul, sub_self]

theorem info_mem {p : ℝ} (hp : FairRange p) (b : Bool) :
    0 ≤ info p b ∧ info p b ≤ 2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hc := coin_range hp b
  have hi : log (1/4) = -2 * log 2 := by
    rw [show (1 : ℝ)/4 = (2 ^ (2 : ℕ) : ℝ)⁻¹ by norm_num, log_inv, log_pow]
    norm_num
  unfold info
  constructor
  · exact div_nonneg (neg_nonneg.mpr (log_nonpos (coin_pos hp b).le
      (by linarith [hc.2]))) hl.le
  · rw [div_le_iff₀ hl]
    linarith [log_le_log (by norm_num : 0 < (1 : ℝ)/4) hc.1]

theorem fluctuation_abs {p : ℝ} (hp : FairRange p) (b : Bool) :
    |fluctuation p b| ≤ 2 := by
  have hbit := bits_nonneg (show 0 ≤ p by linarith [hp.1]) (show p ≤ 1 by linarith [hp.2])
  have h := info_mem hp b
  unfold fluctuation
  exact abs_le.mpr ⟨by linarith [bits_le_one p], by linarith⟩

theorem coin_exp_bound {p a : ℝ} (hp : FairRange p) (ha : |a| ≤ 1/2) :
    ∑ b, coin p b * exp (a * fluctuation p b) ≤ exp (4 * a ^ 2) := by
  have h₁ (b : Bool) : exp (a * fluctuation p b) ≤
      (4 * a ^ 2 + 1) + a * fluctuation p b := by
    have hsmall : |a * fluctuation p b| ≤ 1 := by
      rw [abs_mul]
      linarith [mul_le_mul ha (fluctuation_abs hp b) (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)/2)]
    have hs : fluctuation p b ^ 2 ≤ 4 := by
      obtain ⟨hl, hr⟩ := abs_le.mp (fluctuation_abs hp b)
      nlinarith
    have h := (abs_le.mp (abs_exp_sub_one_sub_id_le hsmall)).2
    rw [mul_pow] at h
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg a)]
  calc
    _ ≤ ∑ b, coin p b * ((4 * a ^ 2 + 1) + a * fluctuation p b) :=
      sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h₁ b) (coin_pos hp b).le)
    _ = (∑ b, coin p b) * (4 * a ^ 2 + 1) + a * ∑ b, coin p b * fluctuation p b := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (by intros; ring)
    _ ≤ _ := by simpa only [coin_total, fluctuation_mean, one_mul, mul_zero, add_zero]
      using add_one_le_exp (4 * a ^ 2)

end CriticalPartners
