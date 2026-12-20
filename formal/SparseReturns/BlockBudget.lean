import SparseReturns.Precision

/-! # An explicit budget for a variable number of blocks -/

namespace SparseReturns
noncomputable section
open Real

variable {b d N : ℕ} {T η : ℝ}

theorem block_count (hb : 0 < b) (hd : 2^b ≤ d) :
    ∃ n : ℕ, 0 < n ∧ 4*d ≤ (2^b)^n ∧ (n:ℝ)*b ≤ 8*log d := by
  have h₂ : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hbn : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hp : 0 < b*log 2 := by positivity
  have hdp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hq : b*log 2 ≤ log d := by
    have hd' : (2:ℝ)^b ≤ d := by exact_mod_cast hd
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hd'
  have hr : 0 < log (4*d) := Real.log_pos (by
    have h₀ : 1 ≤ (d:ℝ) := by exact_mod_cast hdp
    linarith)
  let n := ⌈log (4*d)/(b*log 2)⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hr hp)
  have hl : log (4*d) ≤ n*(b*log 2) := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : ((n:ℝ)-1)*(b*log 2) ≤ log (4*d) := by
    apply (le_div_iff₀ hp).mp
    have ht : (n:ℝ) < log (4*d)/(b*log 2)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨n,hn,?_,?_⟩
  · have hw : 4*(d:ℝ) ≤ ((2:ℝ)^b)^n := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rwa [Real.log_pow,Real.log_pow]
    exact_mod_cast hw
  · rw [Real.log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num,
        Real.log_pow] at hu
    norm_num only [Nat.cast_ofNat] at hu
    have hh : log 2 ≤ b*log 2 := by nlinarith
    have hg := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)*b by positivity)
    nlinarith

theorem block_card (hT : 100 ≤ T) (he : 0 < η)
    (hb : 16 ≤ b*η) (hd : 2^b ≤ d) (hq : η*log d ≤ T)
    (hN : exp (η*log d) ≤ (N:ℝ)) (hfit : 8*T < η*side T) :
    ∃ n : ℕ, 0 < n ∧ 4*d ≤ (2^b)^n ∧ n*b < side T ∧
      4*exp (n*(b*η/16)) ≤ (min (side T) N : ℕ) := by
  have hbp : 0 < b := by
    by_contra! h
    have hb₀ : b = 0 := by omega
    norm_num [hb₀] at hb
  obtain ⟨n,hn,hnL,hnq⟩ := block_count hbp hd
  have hneq := mul_le_mul_of_nonneg_right hnq he.le
  have hlog : 8 ≤ η*log d := by
    have hd' : (2:ℝ)^b ≤ d := by exact_mod_cast hd
    have hl := Real.log_le_log (by positivity) hd'
    rw [Real.log_pow] at hl
    have hw : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have hu := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) b)
    nlinarith [mul_le_mul_of_nonneg_left (hu.trans hl) he.le]
  refine ⟨n,hn,hnL,?_,?_⟩
  · have ht : (n:ℝ)*b < side T := by
      apply lt_of_mul_lt_mul_left _ he.le
      nlinarith
    exact_mod_cast ht
  · have hu : exp (η*log d)/2 ≤ (min (side T) N : ℕ) := by
      rw [Nat.cast_min]
      have ht : exp T < (side T:ℝ)+1 := Nat.lt_floor_add_one _
      have hm : 1 ≤ (side T:ℝ) := by exact_mod_cast side_pos hT
      exact le_min (by linarith [Real.exp_le_exp.mpr hq]) (by linarith [Real.exp_pos (η*log d)])
    refine le_trans ?_ hu
    have he' : (8:ℝ) ≤ exp 4 := by
      have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
      have ht := pow_le_pow_left₀ (by norm_num) h2 4
      rw [← Real.exp_nat_mul] at ht
      norm_num at ht
      linarith
    have hstep := Real.exp_le_exp.mpr (show 4 + n*(b*η/16) ≤ η*log d by nlinarith)
    rw [Real.exp_add] at hstep
    linarith [mul_le_mul_of_nonneg_right he' (Real.exp_pos (n*(b*η/16))).le]

end
end SparseReturns
