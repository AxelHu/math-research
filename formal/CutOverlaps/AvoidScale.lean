import CutOverlaps.ClusterScale

/-! The number of targets is bounded before the radius exponent
is chosen. At time 2 L N the factor from every possible prefix
has already been absorbed in the radius. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Avoid
open Components

theorem residual_scale {δ : ℝ} (pos : 0 < δ) :
    ∃ B : ℕ, 0 < B ∧ 4 * tolerance B ≤ δ := by
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul 4
  rw [mul_zero] at tend
  obtain ⟨B,hB,gap⟩ := ((eventually_gt_atTop 0).and (tend.eventually (gt_mem_nhds pos))).exists
  exact ⟨B,hB,by rw [tolerance_nat]; exact gap.le⟩

def exponent (D a L B : ℕ) := 2*D*a*L+B

theorem radius_cost {D a L B N i : ℕ} {δ : ℝ} (small : 4*tolerance B ≤ δ)
    (hn : 0 < N) (early : i < 2*(L*N)) :
    (2:ℝ)^(D*(a*i)) * (4*tolerance ((exponent D a L B * N:ℕ) : ℝ)) ≤ δ := by
  have budget : B + D*(a*i) ≤ exponent D a L B * N := calc
    _ ≤ B*N + D*(a*(2*(L*N))) := by
      exact Nat.add_le_add (Nat.le_mul_of_pos_right B hn)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ early.le))
    _ = _ := by unfold exponent; ring
  rw [mul_left_comm,tolerance_cost]
  exact (mul_le_mul_of_nonneg_left (tolerance_anti (le_sub_iff_add_le.mpr
    (by exact_mod_cast budget))) (by norm_num : (0:ℝ) ≤ 4)).trans small

end CutOverlaps.Avoid
