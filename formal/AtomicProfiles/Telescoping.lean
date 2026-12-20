import AtomicProfiles.Cutoff

/-! The rank immediately below a dyadic threshold and a countable
telescoping estimate with a free fixed-point component at index zero. -/

noncomputable section
namespace AtomicProfiles
open Finset

lemma rank_scale {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    ∃ j k : ℕ, 0 < k ∧ k ≤ r ∧ r ≤ m*2^j-1 ∧ ∀ i < j, m*2^i ∣ k := by
  have hex : ∃ j : ℕ, r < m*2^j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt r (show 1 < (2:ℕ) by decide)
    exact ⟨j, hj.trans_le (Nat.le_mul_of_pos_left _ hm)⟩
  let j := Nat.find hex
  have hj : r < m*2^j := Nat.find_spec hex
  by_cases hz : j = 0
  · exact ⟨j, 1, by decide, hr, by omega, fun i hi => by omega⟩
  have hk : m*2^(j-1) ≤ r :=
    le_of_not_gt (Nat.find_min hex (show j-1 < j by omega))
  exact ⟨j, m*2^(j-1), by positivity, hk, by omega,
    fun i hi => Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))⟩

theorem drop_estimate {a z : ℕ → ℝ} {j : ℕ} (hn : ∀ i, 0 ≤ a i)
    (hz : ∀ i, 0 ≤ z i) (h₀ : a 0 = 0) (he : ∀ i < j, a (i+1) = 0)
    (hd : ∀ i, j ≤ i → a (i+1) ≤ z i - z (i+1)) :
    ∑' i, a i ≤ z j := by
  have hs (n : ℕ) : (∑ i ∈ range (n+1), a i) ≤ z j - z (max j n) := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [sum_range_succ]
      rcases lt_or_ge n j with h|h
      · rw [he n h, add_zero, max_eq_left h]
        rwa [max_eq_left h.le] at ih
      · rw [max_eq_right (by omega : j ≤ n+1)]
        rw [max_eq_right h] at ih
        exact (add_le_add ih (hd n h)).trans_eq (by ring)
  apply Real.tsum_le_of_sum_range_le hn
  rintro (_|n)
  · simpa using hz j
  · exact (hs n).trans (sub_le_self _ (hz _))

end AtomicProfiles
