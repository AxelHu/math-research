import PowerRecovery.Factorial

/-! The factorial ratio absorbs the losses due to rounding all nodes. -/

noncomputable section
namespace PowerRecovery.Grid

open Real Finset

theorem ratio_step {n j i : ℕ} (hne : 1 ≤ n) (hn : j ≤ n) (hi : i < j) :
    (((n-j : ℕ) : ℝ)+i+1) * exp ((j : ℝ)/(2*n)) ≤ (n : ℝ)+i+1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hne
  have ht : (i : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast (le_trans hi hn)
  rw [Nat.cast_sub hn, ← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) (by positivity))
  field_simp
  nlinarith

theorem ratio {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    fac n ^ 2 * exp ((j : ℝ)^2/(2*n)) ≤ fac (n-j) * fac (n+j) := by
  have h := fac_shift (n-j) j
  rw [Nat.sub_add_cancel hn] at h
  have hprod := prod_le_prod (s := range j) (fun i _ => mul_nonneg
    (by positivity : 0 ≤ (((n-j : ℕ) : ℝ)+i+1)) (exp_pos _).le)
    (fun i hi => ratio_step (hj.trans hn) hn (mem_range.mp hi))
  rw [prod_mul_distrib,prod_const,card_range, ← exp_nat_mul, ← mul_div_assoc,
    ← pow_two] at hprod
  rw [fac_shift n j, pow_two, mul_assoc, mul_left_comm (fac (n-j))]
  refine mul_le_mul_of_nonneg_left ?_ (fac_pos _).le
  rw [h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (fac_pos _).le

end PowerRecovery.Grid
