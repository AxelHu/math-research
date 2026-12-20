import PowerRecovery.Ideal

/-! A lower bound for every product of relative spacings, with an
explicit exponential margin before rounding the component parameters. -/

noncomputable section
namespace PowerRecovery.Grid

open Real Finset

theorem abs_lower {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    fac (n-j) * fac (n+j) ≤
      4 * ∏ i ∈ (range (n+1)).erase j, |t i ^ 2 - t j ^ 2| := by
  let s := (range (n+1)).erase j
  have h0 : 0 ∈ s := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have ht : t j = j := if_neg (by omega)
  have e : (∏ i ∈ s.erase 0, |t i ^ 2 - t j ^ 2|) =
      ∏ i ∈ s.erase 0, |(i : ℝ)^2 - (j : ℝ)^2| := by
    refine prod_congr rfl fun i hi => ?_
    rw [ht, show t i = i from if_neg (mem_erase.mp hi).1]
  rw [← square_product hj hn, ← mul_prod_erase s _ h0, ← mul_prod_erase s _ h0,
    e, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => abs_nonneg _)
  have hp : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  rw [ht, t_zero, Nat.cast_zero, abs_of_nonpos (by nlinarith : (0 : ℝ)^2 - j^2 ≤ 0)]
  linarith [neg_le_abs ((1/2 : ℝ)^2 - j^2), show (1 : ℝ) ≤ j^2 by nlinarith]

theorem ideal_positive_index {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    exp ((j : ℝ)^2 / (2*n)) * (j : ℝ)^2 ≤
      ∏ i ∈ (range (n+1)).erase j, ideal j i := by
  have hprod := (ratio hj hn).trans (abs_lower hj hn)
  have he := t_erase hj hn
  simp only [ideal, prod_div_distrib]
  rw [le_div_iff₀ (prod_pos fun i _ => pow_pos (t_pos i) 2)]
  apply (mul_le_mul_iff_right₀ (show 0 < (4 : ℝ) by norm_num)).mp
  have hp := congrArg (fun r : ℝ => r * (4 * exp ((j : ℝ)^2/(2*n)))) he
  dsimp only at hp
  linarith only [hprod, hp]

theorem margin {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    exp (t j ^ 2 / (2*n)) ≤
      envelope j * ∏ i ∈ (range (n+1)).erase j, ideal j i := by
  by_cases h : j = 0
  · rw [h, t_zero, show envelope 0 = 4 from if_pos rfl]
    have hp : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : (1/2 : ℝ)^2/(2*n) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hx := one_sub_le_exp_neg ((1/2 : ℝ)^2/(2*n))
    rw [exp_neg, ← one_div] at hx
    have h1 := (le_div_iff₀ (exp_pos _)).mp (show 1/2 ≤ 1 / exp ((1/2 : ℝ)^2/(2*n))
      from (show _ ≤ 1 - (1/2 : ℝ)^2/(2*n) by linarith).trans hx)
    linarith only [h1,ideal_zero n]
  · rw [envelope, if_neg h, t, if_neg h, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact (ideal_positive_index (by omega : 1 ≤ j) hj).trans
      (le_mul_of_one_le_left (prod_nonneg fun i _ => ideal_nn j i) (by norm_num))

end PowerRecovery.Grid
