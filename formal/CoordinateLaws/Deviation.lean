import CoordinateLaws.Bins

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

theorem meanLog_between {d : ι → ℕ} {a b : ℝ} (hd : 0 < mass d)
    (hb : ∀ i, 0 < d i → a ≤ log (d i) ∧ log (d i) ≤ b) :
    a ≤ meanLog d ∧ meanLog d ≤ b := by
  constructor
  · rw [← mul_le_mul_iff_left₀ hd, meanLog_mul hd, mass, mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h : d i = 0
    · simp [h]
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (hb i (Nat.pos_of_ne_zero h)).1 (Nat.cast_nonneg _)
  · rw [← mul_le_mul_iff_left₀ hd, meanLog_mul hd, mass, mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h : d i = 0
    · simp [h]
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (hb i (Nat.pos_of_ne_zero h)).2 (Nat.cast_nonneg _)

theorem slice_meanLog {c : ι → ℕ} {k : ℕ} (hd : 0 < mass (slice c k)) :
    k * log 2 ≤ meanLog (slice c k) ∧ meanLog (slice c k) ≤ k * log 2 + log 2 := by
  apply meanLog_between hd
  intro i hi
  by_cases he : level (c i) = k
  · rw [slice, if_pos he] at hi ⊢
    simpa only [he] using log_level hi
  · simp [slice, he] at hi

theorem slice_deviation {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ} {k : ℕ}
    (hd : 0 < mass (slice c k)) {i : ι} (hi : 0 < c i) (he : level (c i) = k) :
    (q - 1) * log (c i) ≤ (q - 1) * meanLog (slice c k) + (1 + q) * log 2 := by
  have ⟨hl, hu⟩ := log_level hi
  rw [he] at hl hu
  have ⟨hl', hu'⟩ := slice_meanLog hd
  have h₁ := mul_le_mul_of_nonneg_left (show log (c i) ≤ meanLog (slice c k) + log 2
    by linarith) hq
  linarith

theorem contribution_le {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ} (hc : ∀ i, 0 < c i)
    {k : ℕ} (hd : 0 < mass (slice c k)) :
    contribution q c k ≤ mass (slice c k) *
        exp ((q - 1) * meanLog (slice c k) + (1 + q) * log 2) := by
  rw [contribution, sum_filter, mass, sum_mul]
  apply sum_le_sum
  intro i _
  by_cases he : level (c i) = k
  · rw [if_pos he, slice, if_pos he, exp_count (hc i)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (slice_deviation hq hd (hc i) he))
      (Nat.cast_nonneg _)
  · simp [slice, he]

end CoordinateLaws
