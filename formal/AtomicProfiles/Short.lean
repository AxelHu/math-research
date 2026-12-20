import AtomicProfiles.Rates

/-! Truncated rates impose a genuine integer bound on message length. -/

noncomputable section
namespace AtomicProfiles
open Finset

theorem short_prefix {m J : ℕ} (hm : 0 < m) {q : ℕ → ℕ}
    (h : ∑ j ∈ range J, rate m j * q j < 1) :
    ∑ j ∈ range J, (j+1) * q j < m := by
  have step (j : ℕ) (hj : j ∈ range J) :
      (((j+1) * q j : ℕ) : ℝ) = m * (rate m j * q j) := by
    rcases le_total (j+1) m with hle|hge
    · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, rate_order hm hle, mul_assoc]
    have hq : (q j:ℝ) < 1 := by
      have hs := single_le_sum (s := range J) (f := fun i => rate m i * q i)
        (fun i _ => mul_nonneg (rate_nonneg m i) (Nat.cast_nonneg (q i))) hj
      dsimp only at hs
      rw [rate_one hm hge, one_mul] at hs
      exact hs.trans_lt h
    have hq' : q j = 0 := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (show q j < 1 by exact_mod_cast hq))
    simp [hq']
  have ht := sum_congr (s₁ := range J) rfl step
  rw [← Nat.cast_sum, ← mul_sum] at ht
  have hh : (((∑ j ∈ range J, (j+1)*q j) : ℕ) : ℝ) < m := by
    rw [ht]
    exact mul_lt_of_lt_one_right (by positivity) h
  exact_mod_cast hh

end AtomicProfiles
