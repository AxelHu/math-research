import PowerRecovery.Transfer

/-! The complete, query-independent choice of indices and weights. -/

noncomputable section
namespace PowerRecovery.Grid

open Real Finset

variable {n : ℕ} {D : ℝ}

theorem condition (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (j : Fin (n+1)) :
    (nodes n D j + 2*D)^n / nodeProduct (nodes n D) j ≤ envelope j := by
  have hprod : 0 < nodeProduct (nodes n D) j :=
    prod_pos fun i hi => abs_pos.mpr (sub_ne_zero.mpr
      ((injective_nodes hn hD).ne (mem_erase.mp hi).1.symm))
  have h := uniform_product hn hD j
  rw [prod_fin_erase j (ideal j)] at h
  have hm := margin hn (Nat.le_of_lt_succ j.isLt)
  have hp : 0 < ∏ i ∈ (range (n+1)).erase j.val, ideal j i := by
    exact pos_of_mul_pos_right ((exp_pos _).trans_le hm) (envelope_nonneg _)
  rw [div_le_iff₀ hprod]
  refine (mul_le_mul_iff_left₀ hp).mp ?_
  refine (h.trans (mul_le_mul_of_nonneg_left hm hprod.le)).trans_eq ?_
  ring

theorem ordinary_probe (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (j : Fin (n+1)) :
    48 * param (index n D j) ≤ 256 * L n D := by
  change 48 * nodes n D j ≤ _
  linarith only [L_lower hn hD, center_upper hn hD j,
    (abs_le.mp (node_approx hn hD j)).2]

theorem high_probe (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) :
    3 * (256 * L n D) ≤ param (rounded (1024 * L n D)) := by
  have h := L_lower hn hD
  linarith only [h,(abs_le.mp (rounded_bounds (show 2 ≤ 1024 * L n D by linarith))).1]

end PowerRecovery.Grid
