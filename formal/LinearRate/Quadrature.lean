import LinearRate.Costs

/-! The sharp correction for a finite number of midpoint rows. Telescoping
the optimal remainder avoids having to modify the last, clipped row. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

def weight (n : ℕ) : ℝ := 1 - 1 / (2*(n:ℝ)+1)^2

theorem weight_zero : weight 0 = 0 := by norm_num [weight]

theorem weight_mono : Monotone weight := by
  intro i j hij
  have h : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
  unfold weight
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) _

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  (weight_zero.ge).trans (weight_mono (Nat.zero_le _))

theorem weight_le (n : ℕ) : weight n ≤ 1 :=
  sub_le_self _ (by positivity)

theorem weight_pos {n : ℕ} (hn : 1 ≤ n) : 8/9 ≤ weight n :=
  (show 8/9 ≤ weight 1 by norm_num [weight]).trans (weight_mono hn)

theorem remainder_step {a u b : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hb : 0 < b) :
    (a+u)^3 / (b+2)^2 ≤ a^3 / 4 + u^3 / b^2 := by
  field_simp
  have hp := mul_nonneg (sq_nonneg (b*a - 2*u))
    (show 0 ≤ b*(b+4)*a + 4*(b+1)*u by positivity)
  linarith only [hp]

theorem weighted_step (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    3*a*(max 0 (t-a/2))^2 + weight n * (max 0 (t-a))^3 ≤
      weight (n+1) * (max 0 t)^3 := by
  rcases le_total (t-a/2) 0 with hh | hh
  · rw [max_eq_left hh, max_eq_left (show t-a ≤ 0 by linarith only [hh, ha])]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add]
    exact mul_nonneg (weight_nonneg _) (pow_nonneg (le_max_left _ _) _)
  have ht : 0 ≤ t := by linarith only [hh, ha]
  rw [max_eq_right hh, max_eq_right ht]
  rcases le_total (t-a) 0 with h | h
  · rw [max_eq_left h, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
    have hs : 0 ≤ 3*a*t-a^2-t^2 := by
      linarith only [mul_nonneg (show 0 ≤ 2*t-a by linarith only [hh]) ha,
        mul_nonneg (show 0 ≤ a-t by linarith only [h]) ht]
    have hr := mul_nonneg (show 0 ≤ a-t by linarith only [h]) hs
    have hu := mul_le_mul_of_nonneg_right (weight_pos (by omega : 1 ≤ n+1)) (pow_nonneg ht 3)
    linarith only [hr, hu, pow_nonneg ht 3]
  rw [max_eq_right h]
  let b := 2*(n:ℝ)+1
  have hr := remainder_step ha h (by unfold b; positivity : 0 < b)
  rw [show a + (t-a) = t by ring] at hr
  have he : weight (n+1) = 1 - 1/(b+2)^2 := by
    unfold weight b
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [he, show weight n = 1 - 1/b^2 from rfl]
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr]

variable {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) (r : X → ℕ)

theorem rows_square (hr : Measurable r) (i : ℕ) (t : ℝ) (n j : ℕ) :
    3 * (∑ k ∈ range n, atom μ r i (j+k) * (max 0 (t - center μ r i (j+k)))^2) ≤
      weight n * (max 0 (t - before μ r i j))^3 := by
  induction n generalizing j with
  | zero => simp [weight_zero]
  | succ n ih =>
    have he (k : ℕ) : j + (k+1) = j+1+k := by omega
    have hh := ih (j+1)
    rw [before_step μ r hr, ← sub_sub] at hh
    have hu := weighted_step n (show 0 ≤ atom μ r i j from ENNReal.toReal_nonneg)
      (t - before μ r i j)
    rw [sum_range_succ', Nat.add_zero]
    have hsum : (∑ k ∈ range n, atom μ r i (j+(k+1)) *
        (max 0 (t - center μ r i (j+(k+1))))^2) =
        ∑ k ∈ range n, atom μ r i (j+1+k) * (max 0 (t - center μ r i (j+1+k)))^2 := by
      apply sum_congr rfl
      intro k _
      rw [he k]
    rw [hsum]
    rw [show t - center μ r i j = t - before μ r i j - atom μ r i j / 2 by unfold center; ring]
    linarith only [hu, hh]

theorem available_rows (hr : Measurable r) (i d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ k ∈ range (d-i), atom μ r i (i+k) * (max 0 (t-center μ r i (i+k)))^2) ≤
      weight (d-i) * t^3 / 3 := by
  have hu := rows_square μ r hr i t (d-i) i
  have he : before μ r i i = 0 := by
    unfold before
    rw [show beforeSet r i i = ∅ from Set.eq_empty_of_forall_notMem
      (fun _ h => h.2.not_ge h.1), measureReal_empty]
  rw [he, sub_zero, max_eq_right ht] at hu
  linarith only [hu]

end LinearRate
