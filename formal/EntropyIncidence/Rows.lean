import EntropyIncidence.Cell

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {w : ι → κ → ℝ} {q s x : ℝ}

theorem Joint.cost_row (h : Joint w) (i : ι) (U : Finset κ)
    (hc : (((active (w i)) ∩ U).card : ℝ) ≤ exp s) (q : ℝ) :
    ∑ j ∈ U, w i j * tilt q (rows w i) * exp (info w i j - s) ≤
      rows w i * tilt q (rows w i) := by
  let a := rows w i * tilt q (rows w i)
  have ha : 0 ≤ a := mul_nonneg (h.rowLaw.nonneg i) (exp_pos _).le
  let V := (active (w i)) ∩ U
  let cost (j : κ) := w i j * tilt q (rows w i) * exp (info w i j - s)
  have hsum : ∑ j ∈ V, cost j = ∑ j ∈ U, cost j := by
    refine Finset.sum_subset Finset.inter_subset_right ?_
    intro j hj he
    have hx : w i j ≤ 0 := not_lt.mp fun hp =>
      he (Finset.mem_inter.mpr ⟨(mem_active _ _).mpr hp, hj⟩)
    simp [cost, le_antisymm hx (h.nonneg i j)]
  change ∑ j ∈ U, cost j ≤ a
  rw [← hsum]
  calc
    _ ≤ ∑ _j ∈ V, a/exp s := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hp : 0 < w i j := (mem_active _ _).mp (Finset.mem_inter.mp hj).1
      have hb := h.cell_le i j
      have hj' := hp.trans_le hb
      have hh : cost j = (w i j / cols w j) * (a/exp s) := by
        unfold cost a info
        rw [exp_sub, exp_sub, exp_log (h.row_pos hp), exp_log hj']
        ring
      rw [hh]
      exact mul_le_of_le_one_left (div_nonneg ha (exp_pos _).le)
        ((div_le_one hj').mpr hb)
    _ = V.card * (a/exp s) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ a := by
      have ht := mul_le_mul_of_nonneg_right hc (div_nonneg ha (exp_pos s).le)
      rwa [mul_div_cancel₀ _ (exp_pos s).ne'] at ht

theorem Joint.both_costs (h : Joint w) (U : Finset κ)
    (hc : ∀ i, (((active (w i)) ∩ U).card : ℝ) ≤ exp (s+x))
    (hr : ∀ i, (((active (w i)) ∩ Uᶜ).card : ℝ) ≤ exp s) (q : ℝ) :
    (∑ i, ∑ j, w i j * tilt q (rows w i) *
      exp (info w i j - (if j ∈ U then s+x else s))) ≤ 2 * powerSum q (rows w) := by
  rw [powerSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_sum_compl U, two_mul]
  apply add_le_add
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (h.cost_row i U (hc i) q)
    intro j hj
    rw [if_pos hj]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (h.cost_row i Uᶜ (hr i) q)
  intro j hj
  rw [if_neg (Finset.mem_compl.mp hj)]

end EntropyIncidence
