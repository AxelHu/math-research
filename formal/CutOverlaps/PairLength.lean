import CutOverlaps.PairRecover

/-! A block length linear in the precision absorbs both the
image diameter and the sum of all deterministic errors. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Line.Packets
open Phase Components

theorem budget {ρ K : ℝ} (small : ρ ∈ Ioo (0:ℝ) 1) (pos : 0 < K) (C : ℕ) :
    ∃ d : ℕ, C ≤ d ∧ ∀ L : ℕ, K * ρ ^ (d * (L+1)) ≤ period L := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one small.1.le small.2
  have p : 0 < min K⁻¹ (1/2) := lt_min (inv_pos.mpr pos) (by norm_num)
  obtain ⟨d,large,tiny⟩ := ((eventually_ge_atTop C).and (lim.eventually
    (gt_mem_nhds p))).exists
  obtain ⟨one,two⟩ := lt_min_iff.mp tiny
  refine ⟨d,large,fun L => ?_⟩
  rw [pow_mul,pow_succ',←mul_assoc,period,tolerance_nat]
  have k : K * ρ^d ≤ 1 :=
    (mul_le_mul_of_nonneg_left one.le pos.le).trans_eq (mul_inv_cancel₀ pos.ne')
  exact (mul_le_of_le_one_left (pow_nonneg (pow_nonneg small.1.le _) _) k).trans
    (pow_le_pow_left₀ (pow_nonneg small.1.le _) two.le _)

variable {A : Type*} {f : A → ℝ → ℝ}

theorem lengths (d : Distortion.Data f segment) (n C : ℕ) :
    ∃ D : ℕ, ∀ L : ℕ, 0 < L → ∃ b : ℕ, C*(L+1) ≤ b ∧ b ≤ D*L ∧
      d.ρ ^ b ≤ period L ∧ (n:ℝ) * cost d b ≤ period L := by
  let K := (n:ℝ) * (2 * (d.rate / Real.log 2))
  have nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two
    (div_nonneg d.rate_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le))
  obtain ⟨D,big,bound⟩ := budget d.small (add_pos_of_nonneg_of_pos nn zero_lt_one) C
  refine ⟨D*2,?_⟩
  intro L pos
  have le : D*(L+1) ≤ D*2*L := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have pw : 0 ≤ d.ρ ^ (D*(L+1)) := pow_nonneg d.small.1.le _
  refine ⟨D*(L+1),Nat.mul_le_mul_right _ big,le,?_,?_⟩
  · exact (le_mul_of_one_le_left pw (le_add_of_nonneg_left nn)).trans (bound L)
  calc
    _ = K * d.ρ ^ (D*(L+1)) := by unfold cost K; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pw).trans
      (bound L)

end CutOverlaps.Line.Packets
