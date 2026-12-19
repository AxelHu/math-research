import CoordinateLaws.Abel

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

/-- The threshold bound retains its dependence on the order q. -/
theorem extract_threshold [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i)
    {q : ℝ} (hq : 0 ≤ q) {M : ℕ} (hm : ∀ i, c i ≤ M) :
    ∃ k, 0 < k ∧ (tail c k).Nonempty ∧
      0 < mass (threshold c k) ∧ (∀ i, threshold c k i ≤ c i) ∧
      score q c (threshold c k) ≤ pressure q c ∧
      pressure q c ≤ score q c (threshold c k) + log (1 + q * log M) / (1 + q) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hM := lt_of_lt_of_le (hc j) (hm j)
  let S := (range (M + 1)).filter fun i => 0 < i
  have hmem : ∀ i, 0 < i → i ≤ M → i ∈ S := by
    intro i hi hiM
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hiM), hi⟩
  obtain ⟨k, hk, hkmax⟩ := exists_max_image S (amplitude q c) ⟨1, hmem 1 (by decide) hM⟩
  have hk' := (mem_filter.mp hk).2
  have hmax : ∀ i, 0 < i → i ≤ M → amplitude q c i ≤ amplitude q c k :=
    fun i hi hiM => hkmax i (hmem i hi hiM)
  have hmo := moment_abel hq hc hM hm hmax
  have hlog : 0 ≤ log M := log_nonneg (by exact_mod_cast hM)
  have hf : 0 < 1 + q * log M := by positivity
  have ha : 0 < amplitude q c k := by
    have hp := lt_of_lt_of_le (moment_pos q c) hmo
    exact pos_of_mul_pos_left hp hf.le
  have ht : (tail c k).Nonempty := by
    by_contra he
    rw [amplitude, not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul] at ha
    exact (lt_irrefl _ ha)
  have hmass : 0 < mass (threshold c k) := by
    rw [mass_threshold]
    exact mul_pos (by exact_mod_cast card_pos.mpr ht) (by exact_mod_cast hk')
  refine ⟨k, hk', ht, hmass, threshold_le c k,
    score_le_pressure hq hmass (threshold_le c k), ?_⟩
  have hu := log_le_log (moment_pos q c) hmo
  rw [log_mul ha.ne' hf.ne'] at hu
  rw [score_threshold q hk' ht, pressure, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem threshold_zero [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    ∃ d, 0 < mass d ∧ (∀ i, d i ≤ c i) ∧ score 0 c d = pressure 0 c := by
  have hm : ∀ i, c i ≤ ∑ j, c j := fun i =>
    single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨k, _, _, hd, hs, hl, hu⟩ := extract_threshold hc (le_refl (0 : ℝ)) hm
  simp at hu
  exact ⟨_, hd, hs, le_antisymm hl hu⟩

theorem threshold_one [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    score 1 c c = pressure 1 c := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [pressure_eq hc]
  simp [prob_sum (mass_pos (hc j)), score]

end CoordinateLaws
