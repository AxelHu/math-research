import AtomicProfiles.Hamming

/-! The block rates in the finite concentration theorem. -/

noncomputable section
namespace AtomicProfiles

lemma rate_nonneg (m j : ℕ) : 0 ≤ rate m j := by
  unfold rate
  positivity

lemma rate_succ (m j : ℕ) : rate m (j+1) ≤ 2 * rate m j := by
  unfold rate
  rcases le_total 1 (((j:ℝ)+1)/m) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by norm_num)
  rw [min_eq_right h]
  apply (min_le_right _ _).trans
  rw [← mul_div_assoc, Nat.cast_succ]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

lemma rate_antitone {m n : ℕ} (hm : 0 < m) (h : m ≤ n) (j : ℕ) :
    rate n j ≤ rate m j := by
  exact min_le_min le_rfl
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast h))

lemma rate_start {m A : ℕ} (hm : 0 < m) (hA : 0 < A) :
    rate (A*m) 0 * m ≤ 1 / (A:ℝ) := by
  unfold rate
  apply (mul_le_mul_of_nonneg_right (min_le_right 1 _) (Nat.cast_nonneg m)).trans
  rw [Nat.cast_mul, Nat.cast_zero, zero_add]
  field_simp
  exact le_rfl

lemma rate_one {m j : ℕ} (hm : 0 < m) (hj : m ≤ j+1) : rate m j = 1 :=
  min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast hj))

lemma rate_order {m j : ℕ} (hm : 0 < m) (hj : j+1 ≤ m) :
    (j:ℝ)+1 = m * rate m j := by
  have ht : ((j:ℝ)+1)/m ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
  rw [rate, min_eq_right ht, mul_div_cancel₀ _ (by positivity)]

end AtomicProfiles
