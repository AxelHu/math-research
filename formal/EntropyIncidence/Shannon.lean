import EntropyIncidence.Optimum

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {p : ι → ℝ} {q : ℝ}

theorem Law.exponential (hp : Law p) (q : ℝ) :
    exp ((1-q) * shannon p) ≤ powerSum q p := by
  have hs : (∑ i, ((1-q) * (p i * -log (p i) - p i * shannon p) + p i)) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hp.sum, one_mul, shannon, sub_self, mul_zero, zero_add]
  calc
    _ = exp ((1-q) * shannon p) *
        ∑ i, ((1-q) * (p i * -log (p i) - p i * shannon p) + p i) := by rw [hs, mul_one]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      let t := (1-q)*(-log (p i)) - (1-q)*shannon p
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp t)
        (mul_nonneg (hp.nonneg i) (exp_pos ((1-q) * shannon p)).le)
      rw [mul_assoc (p i) _ (exp t), ← exp_add,
        show (1-q) * shannon p + t = (1-q)*(-log (p i)) from by unfold t; ring] at h
      apply le_trans _ h
      unfold t
      exact le_of_eq (by ring)

theorem Law.shannon_lower (hp : Law p) (hq : q ≤ 1) :
    shannon p ≤ renyi q p := by
  rcases eq_or_lt_of_le hq with h|h
  · simp [h, renyi]
  rw [renyi, if_neg h.ne, le_div_iff₀ (sub_pos.mpr h), mul_comm]
  exact (le_log_iff_exp_le (hp.powerSum_pos q)).mpr (hp.exponential q)

theorem Law.shannon_upper (hp : Law p) (hq : 1 ≤ q) :
    renyi q p ≤ shannon p := by
  rcases eq_or_lt_of_le hq with h|h
  · simp [← h, renyi]
  rw [renyi, if_neg h.ne', div_le_iff_of_neg (sub_neg.mpr h), mul_comm]
  exact (le_log_iff_exp_le (hp.powerSum_pos q)).mpr (hp.exponential q)

theorem Law.min_le_shannon (hp : Law p) : -log (peak p) ≤ shannon p := by
  simpa only [renyi, if_true] using hp.floor (le_peak p) 1

end EntropyIncidence
