import HolomorphicOverlaps.PlaneDiskPower

/-!
# The linear precision loss for any fixed target power
-/

noncomputable section
namespace HolomorphicOverlaps
open Set Metric Filter Topology

lemma absorb_power (C : ℝ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, 0 < k → ∃ j : ℕ,
      (1/2 : ℝ)^(M*k) ≤ t^j ∧ C * (1/2)^j ≤ (1/2 : ℝ)^(N*k) := by
  have hl : Tendsto (fun n : ℕ => C * (1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)).const_mul C
  obtain ⟨d, hd⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨u, hu⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨u*(N+d)+1, Nat.succ_pos _, ?_⟩
  intro k hk
  refine ⟨N*k+d, ?_, ?_⟩
  · have haux : N*k+d ≤ (N+d)*k := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right d hk) _
    have h₁ := Nat.mul_le_mul_left u haux
    have h₂ : u*(N*k+d) ≤ (u*(N+d)+1)*k := by
      rw [Nat.add_mul, Nat.mul_assoc]
      exact h₁.trans (Nat.le_add_right _ _)
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) h₂).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hu.le _
  · rw [pow_add, mul_comm ((1/2 : ℝ)^(N*k)), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hd.le

theorem choose_order {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, (1/4 : ℝ)^(n+1) ≤ c/2 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hc) (by norm_num : (1/4 : ℝ) < 1)
  exact ⟨n, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans hn.le⟩

end HolomorphicOverlaps
