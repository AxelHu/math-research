import TrigonometricGaps.Minimum

/-!
# Consecutive square frequencies

We use the actual finite set of integer squares. Summing half-periods
gives upper bounds, both by telescoping and by Taylor expansion.
-/

noncomputable section

open Finset

namespace TrigonometricGaps.Squares

/-- The block from the square of N through the square of N + K, inclusive. -/
def block (N K : ℕ) : Finset ℕ := (range (K + 1)).image fun i => (N + i) ^ 2

variable {N K j : ℕ}

theorem mem_block {n : ℕ} : n ∈ block N K ↔ ∃ i ≤ K, (N + i) ^ 2 = n := by
  simp only [block, mem_image, mem_range, Nat.lt_succ_iff]

private theorem inj_square (N : ℕ) : Function.Injective (fun i : ℕ => (N + i) ^ 2) := by
  intro i j h
  exact Nat.add_left_cancel ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h)

theorem card_block (N K : ℕ) : (block N K).card = K + 1 := by
  rw [block, card_image_of_injective _ (inj_square N), card_range]

theorem nonempty_block (N K : ℕ) : (block N K).Nonempty :=
  card_pos.mp (by rw [card_block]; omega)

theorem subset_block (hN : 1 ≤ N) (K : ℕ) : block N K ⊆ Ioc 0 ((N + K) ^ 2) := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := mem_block.mp hn
  exact mem_Ioc.mpr ⟨by positivity, Nat.pow_le_pow_left (Nat.add_le_add_left hi N) 2⟩

/-- Exact reciprocal sum before applying either of the uniform estimates. -/
theorem upper_sum (hN : 1 ≤ N) (K : ℕ) :
    Dual.M (spectrum (block N K)) ≤
      (1 / 2 : ℝ) * ∑ i ∈ range (K + 1), 1 / ((N : ℝ) + i) ^ 2 := by
  letI := (nonempty_block N K).to_subtype
  have hf := spectrum_pos (subset_block hN K)
  obtain ⟨n, hn⟩ := nonempty_block N K
  refine (Dual.half_period_bounds hf ⟨n, hn⟩).2.trans_eq ?_
  unfold spectrum
  rw [sum_coe_sort (block N K) (fun i : ℕ => 1 / (2 * (i : ℝ)))]
  rw [block, sum_image (inj_square N).injOn, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  simp only [one_div, mul_inv_rev]
  ring

private theorem reciprocal_step {a : ℝ} (ha : 0 < a) :
    1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
  calc
    _ ≤ 1 / (a * (a + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    _ = _ := by field_simp; ring

/-- Keeping the last term gives the finite form of the telescoping estimate. -/
theorem upper_telescoping (hN : 1 ≤ N) (K : ℕ) :
    Dual.M (spectrum (block N K)) ≤
      (1 / 2 : ℝ) * (1 / (N : ℝ) ^ 2 + 1 / N - 1 / ((N : ℝ) + K)) := by
  refine (upper_sum hN K).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [sum_range_succ']
  have htail : (∑ i ∈ range K, 1 / ((N : ℝ) + ↑(i + 1 : ℕ)) ^ 2) ≤
      1 / N - 1 / ((N : ℝ) + K) := by
    calc
      _ ≤ ∑ i ∈ range K, (1 / ((N : ℝ) + i) - 1 / ((N : ℝ) + ↑(i + 1 : ℕ))) := by
        refine sum_le_sum fun i _ => ?_
        push_cast
        rw [← add_assoc]
        exact reciprocal_step (by positivity)
      _ = _ := by
        rw [sum_range_sub' (fun i : ℕ => 1 / ((N : ℝ) + i))]
        simp
  simp only [Nat.cast_zero, add_zero]
  linarith

theorem upper (hN : 1 ≤ N) (K : ℕ) :
    Dual.M (spectrum (block N K)) ≤
      (1 / 2 : ℝ) * min (((K : ℝ) + 1) / (N : ℝ) ^ 2) (1 / (N : ℝ) ^ 2 + 1 / N) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine le_min ?_ ?_
  · refine (upper_sum hN K).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    calc
      _ ≤ ∑ _i ∈ range (K + 1), 1 / (N : ℝ) ^ 2 := by
        refine sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · exact (upper_telescoping hN K).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num))

/-- The quadratic estimate is global on the nonnegative half-line. After
clearing denominators the remainder has numerator x³(4a + 3x). -/
private theorem quadratic_step {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    1 / (a + x) ^ 2 ≤ (1 + 3 * (x / a) ^ 2 - 2 * x / a) / a ^ 2 := by
  field_simp
  linarith [show 0 ≤ x ^ 3 * (4 * a + 3 * x) by positivity]

/-- A two-term estimate with an explicit quadratic error, valid without a
smallness restriction on K/N. -/
theorem upper_quadratic (hN : 1 ≤ N) (K : ℕ) :
    Dual.M (spectrum (block N K)) ≤
      ((K : ℝ) + 1) / (2 * (N : ℝ) ^ 2) *
        (1 - (K : ℝ) / N + 3 * ((K : ℝ) / N) ^ 2) := by
  have hn : 0 < (N : ℝ) := by positivity
  have hsum : (∑ i ∈ range (K + 1), (i : ℝ)) * 2 = ((K : ℝ) + 1) * K := by
    have h := sum_range_id_mul_two (K + 1)
    rw [Nat.add_sub_cancel] at h
    have hc := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at hc
    exact hc
  refine (upper_sum hN K).trans ?_
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ i ∈ range (K + 1),
        (1 + 3 * ((K : ℝ) / N) ^ 2 - 2 * i / N) / (N : ℝ) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
      have hik : (i : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      refine (quadratic_step hn (Nat.cast_nonneg i)).trans ?_
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (i : ℝ) / N)
        (div_le_div_of_nonneg_right hik hn.le) 2
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      rw [← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div,
        ← mul_sum, mul_comm 2, hsum]
      push_cast
      ring

end TrigonometricGaps.Squares
