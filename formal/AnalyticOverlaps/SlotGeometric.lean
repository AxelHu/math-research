import AnalyticOverlaps.SlotReturns
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Summing windows of arbitrary length costs a geometric factor. This
module fixes the constants in the binary exponent used for the guards. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset Real

def bitLog (x : ℝ) : ℝ := log x / log 2

def returnCost (d : ℝ) (n L : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(d * n * (↑(L - 1) : ℝ)))

lemma returnCost_pos (d : ℝ) (n L : ℕ) : 0 < returnCost d n L :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma returnCost_pow (d : ℝ) (n j : ℕ) :
    returnCost d n (j+2) = (((2 : ℝ) ^ (-d)) ^ n) ^ (j+1) := by
  unfold returnCost
  rw [show j+2-1 = j+1 by omega, ← neg_mul, ← neg_mul,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

lemma geometric_cost {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hs : M*r ≤ 1/2) (m : ℕ) :
    ∑ j ∈ range m, M^(j+2) * r^(j+1) ≤ 2*(M^2*r) := by
  induction m with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ m ih =>
    have he (j : ℕ) : M^(j+1+2) * r^(j+1+1) = M*r * (M^(j+2)*r^(j+1)) := by
      rw [show j+1+2 = j+2+1 by omega, pow_succ M (j+2), pow_succ r (j+1)]
      ring
    rw [sum_range_succ']
    simp only [he, ← mul_sum, zero_add, pow_one]
    have hb := mul_le_mul_of_nonneg_left ih (mul_nonneg hM hr)
    have hu := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*(M^2*r) by positivity)
    linarith only [hb, hu]

lemma log_le_bitLog {x : ℝ} (hx : 1 ≤ x) : log x ≤ bitLog x := by
  apply (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  exact mul_le_of_le_one_right (log_nonneg hx)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

lemma guard_base {M p d : ℝ} (hM : 1 ≤ M) (hp : 0 < p)
    (hd : 2 * bitLog M + bitLog (1/p) + 4 ≤ d) :
    M^2 * (2 : ℝ) ^ (-d) ≤ p / 16 := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hl16 : log 16 = 4 * log 2 := by
    have h := log_pow (2 : ℝ) 4
    norm_num at h
    exact h
  unfold bitLog at hd
  rw [one_div, log_inv] at hd
  field_simp at hd
  apply (log_le_log_iff (by positivity : 0 < M^2 * (2 : ℝ) ^ (-d))
    (by positivity : 0 < p / 16)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by norm_num),
    log_div hp.ne' (by norm_num), hl16]
  norm_num
  linarith only [hd]

/-- A finite sum suffices and the bound is independent of row length.
Here d is the product of the rate per guard letter and the guard ratio. -/
lemma all_windows {M p d : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hM : 1 ≤ M) (hp : 0 < p) (hp1 : p ≤ 1)
    (hd : 2 * bitLog M + bitLog (1/p) + 4 ≤ d) (m : ℕ) :
    ∑ j ∈ range m, (M^n)^(j+2) * returnCost d n (j+2) ≤ (p/4)^n := by
  let r := ((2 : ℝ)^(-d))^n
  have hr : 0 < r := by unfold r; positivity
  have hm : 1 ≤ M^n := one_le_pow₀ hM
  have hb : (M^n)^2*r ≤ (p/16)^n := by
    have h := pow_le_pow_left₀ (by positivity) (guard_base hM hp hd) n
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul] at h
    exact h
  have hs : M^n*r ≤ 1/2 := by
    have hsmall := pow_le_pow_of_le_one (by positivity : 0 ≤ p/16)
      (show p/16 ≤ 1 by linarith) hn
    rw [pow_one] at hsmall
    have hm2 : M^n ≤ (M^n)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hm2 hr.le).trans (hb.trans (by linarith))
  simp only [returnCost_pow]
  refine (geometric_cost (zero_le_one.trans hm) hr.le hs m).trans ?_
  calc
    _ ≤ 4^n * (p/16)^n := by
      have h4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn
      exact mul_le_mul (by linarith : (2 : ℝ) ≤ 4^n) hb (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, show 4*(p/16) = p/4 by ring]

end AnalyticOverlaps.Slot
