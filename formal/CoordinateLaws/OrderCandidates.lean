import CoordinateLaws.OptimalLoss

/-! One finite pool of count vectors for all orders. Its logarithmic
scores are affine with intercept entropy and slope mean log count. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical
variable {ι : Type*} [Fintype ι]

def pool (c : ι → ℕ) : Finset (ι → ℕ) :=
  (levels c).image (cap c) ∪ (levels c).image (fullPrefix c)

theorem pool_card (c : ι → ℕ) : (pool c).card ≤ 2 * largest c := by
  have h : (levels c).card = largest c := by simp [levels, Nat.card_Icc]
  unfold pool
  apply (card_union_le _ _).trans
  rw [two_mul, ← h]
  exact Nat.add_le_add card_image_le card_image_le

theorem candidate_mem (q : ℝ) {c : ι → ℕ} {k : ℕ} (hk : k ∈ levels c) :
    candidate q c k ∈ pool c := by
  rw [pool, mem_union, candidate]
  split
  · exact Or.inl (mem_image.mpr ⟨k, hk, rfl⟩)
  · exact Or.inr (mem_image.mpr ⟨k, hk, rfl⟩)

theorem pool_feasible [Nonempty ι] {c d : ι → ℕ} (hd : d ∈ pool c) : Feasible c d := by
  rcases mem_union.mp hd with h | h
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
    simpa [candidate] using candidate_feasible 0 hk
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
    simpa [candidate, show ¬(2 : ℝ) ≤ 1 by norm_num] using candidate_feasible 2 hk

theorem raw_affine (q : ℝ) (d : ι → ℕ) : logValue q d = entropy d + q * meanLog d := by
  unfold logValue entropy
  ring

theorem raw_le_iff {q : ℝ} (hq : 0 ≤ q) (c d e : ι → ℕ) :
    logValue q d ≤ logValue q e ↔ score q c d ≤ score q c e := by
  rw [← value_le_iff hq, value, value, exp_le_exp]

theorem mem_of_max {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ}
    (hd : Maximizes q c d) : d ∈ pool c := by
  obtain ⟨k, hk, rfl⟩ := optimal_shape hq hd
  exact candidate_mem q hk

theorem max_of_pool [Nonempty ι] {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ}
    (hd : d ∈ pool c) (h : ∀ e ∈ pool c, logValue q e ≤ logValue q d) :
    Maximizes q c d := by
  refine ⟨pool_feasible hd, ?_⟩
  intro e he
  obtain ⟨k, hk, hs⟩ := dominates hq he
  exact hs.trans ((raw_le_iff hq c _ _).mp (h _ (candidate_mem q hk)))

theorem raw_max [Nonempty ι] {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ}
    (hd : Maximizes q c d) {e : ι → ℕ} (he : e ∈ pool c) :
    logValue q e ≤ logValue q d :=
  (raw_le_iff hq c _ _).mpr (hd.2 _ (pool_feasible he))

theorem largest_slope [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    ∃ e ∈ pool c, ∀ i, log (c i : ℝ) ≤ meanLog e := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hk : largest c ∈ levels c :=
    mem_Icc.mpr ⟨(hc j).trans_le (le_largest c j), le_rfl⟩
  have he : fullPrefix c (largest c) ∈ pool c :=
    mem_union.mpr (Or.inr (mem_image.mpr ⟨_, hk, rfl⟩))
  refine ⟨_, he, ?_⟩
  have hm : log (largest c : ℝ) ≤ meanLog (fullPrefix c (largest c)) :=
    (meanLog_between (a := log (largest c : ℝ)) (b := log (largest c : ℝ))
      (pool_feasible he).2 (by
        intro i hi
        unfold fullPrefix at hi ⊢
        split at hi
        · next h =>
          rw [if_pos h, le_antisymm (le_largest c i) h]
          exact ⟨le_rfl, le_rfl⟩
        · exact False.elim (lt_irrefl _ hi))).1
  exact fun i => (log_le_log (Nat.cast_pos.mpr (hc i))
    (Nat.cast_le.mpr (le_largest c i))).trans hm

end CoordinateLaws.Optimal
