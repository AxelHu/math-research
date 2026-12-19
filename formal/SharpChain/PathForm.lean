import SharpChain.PathScore

noncomputable section

namespace SharpChain

namespace Path

/-- The extremal coefficient as a function of ambient rank span. -/
def sharp (d : ℕ) : ℝ := (↑(d/2) : ℝ) + 11/189 * ↑(d%2)

theorem sharp_pos {d : ℕ} (hd : 2 ≤ d) : 0 < sharp d := by
  have ha : 0 < (↑(d/2) : ℝ) := by exact_mod_cast (by omega : 0 < d/2)
  exact add_pos_of_pos_of_nonneg ha (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem score_to_ratio {a s q : ℝ} (ha : 0 < a)
    (h : ∀ p : ℝ, 2 * p * s - q ≤ a * p^2) :
    s^2 ≤ a*q := by
  have h' := mul_le_mul_of_nonneg_left (h (s/a)) ha.le
  have he := div_mul_cancel₀ s ha.ne'
  have he' : a * (a * (s/a)^2) = s^2 := by
    rw [← mul_assoc, ← pow_two, ← mul_pow, mul_comm a, he]
  rw [he', mul_sub, show a * (2 * (s/a) * s) = 2 * ((s/a)*a) * s by ring, he] at h'
  linarith only [h']

theorem path_score {h x : ℕ → ℝ} (hh : ∀ i, h i ^ 2 ≤ 7/50)
    (hx : ∀ i, 0 ≤ x i) {n : ℕ} (he : x n = 0) (p : ℝ) :
    2*p * ∑ i ∈ Finset.range n, x i -
      ((∑ i ∈ Finset.range n, (1 + h i^2) * x i^2) +
       2 * ∑ i ∈ Finset.range (n-1),
         (89/100 - h i * h (i+1)) * x i * x (i+1)) ≤ capacity n * p^2 := by
  have hl : (∑ i ∈ Finset.range n, link (h i) (h (i+1)) (x i) (x (i+1))) =
      2 * ∑ i ∈ Finset.range (n-1),
        (89/100 - h i * h (i+1)) * x i * x (i+1) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ, he, link_zero_right, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold link coupling
      ring
  have h' := gain_range p hh hx n
  simp only [reward, Finset.sum_sub_distrib] at h'
  rw [hl, ← Finset.mul_sum, sub_sub] at h'
  exact h'

/-- The path inequality for all lengths, with an explicit zero to the right. -/
theorem path_bound {h x : ℕ → ℝ} (hh : ∀ i, h i ^ 2 ≤ 7/50)
    (hx : ∀ i, 0 ≤ x i) {d : ℕ} (hd : 2 ≤ d) (he : x (d-1) = 0) :
    (∑ i ∈ Finset.range (d-1), x i)^2 ≤ sharp d *
      ((∑ i ∈ Finset.range (d-1), (1 + h i^2) * x i^2) +
       2 * ∑ i ∈ Finset.range (d-2),
         (89/100 - h i * h (i+1)) * x i * x (i+1)) := by
  apply score_to_ratio (sharp_pos hd)
  intro p
  have hc : capacity (d-1) = sharp d := by
    unfold capacity sharp
    rw [show d-1+1 = d by omega]
  rw [← hc]
  exact path_score hh hx he p

end Path

end SharpChain
