import CutOverlaps.ClusterScale

/-! A fixed terminal cost can be paid once for each unit of N.
This gives linear word lengths at every prescribed exponential rate. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Components

theorem slope_cost {M ρ : ℝ} (base : 1 ≤ M) (pos : 0 < ρ) (small : ρ < 1)
    (t B : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ N m : ℕ, 0 < N → R*N ≤ m →
      ∃ n : ℕ, m = t+n ∧ ρ^n * M^t ≤ tolerance ((B*N:ℕ):ℝ) := by
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le small).mul_const (M^t)
  rw [zero_mul] at limit
  obtain ⟨w,hw,step⟩ := ((eventually_gt_atTop 0).and
    (limit.eventually (gt_mem_nhds (tolerance_pos B)))).exists
  refine ⟨t+w,by omega,fun N m hn long => ?_⟩
  have enough : t + w*N ≤ m :=
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right t hn) _).trans
      (by rwa [←Nat.add_mul])
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ m from by omega)
  refine ⟨n,rfl,?_⟩
  have posM := zero_lt_one.trans_le base
  calc
    ρ^n * M^t ≤ ρ^(w*N) * (M^t)^N := by
      exact mul_le_mul (pow_le_pow_of_le_one pos.le small.le (by omega))
        (le_self_pow₀ (one_le_pow₀ base) hn.ne') (by positivity) (by positivity)
    _ = (ρ^w*M^t)^N := by rw [pow_mul,mul_pow]
    _ ≤ (tolerance B)^N := pow_le_pow_left₀ (by positivity) step.le _
    _ = tolerance ((B*N:ℕ):ℝ) := by rw [tolerance_nat,tolerance_nat,pow_mul]

end CutOverlaps.Components
