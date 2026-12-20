import PowerRecovery.Interpolation

/-! Bounds for the interpolation weights, uniform over the positions
of the queries and permitting arbitrary repeated powers. -/

noncomputable section
namespace PowerRecovery

open Finset Polynomial

variable {n : ℕ} {z : Fin n → ℝ} {a : Fin (n+1) → ℝ} {v : ℝ}

def nodeProduct (a : Fin (n+1) → ℝ) (j : Fin (n+1)) :=
  ∏ k ∈ univ.erase j, |a j - a k|

theorem basis_abs (hv : ∀ j, a j ≤ v) (j : Fin (n+1)) :
    |(Lagrange.basis univ a j).eval v| =
      (∏ k ∈ univ.erase j, (v-a k)) / nodeProduct a j := by
  rw [Lagrange.basis, eval_prod, ← Real.norm_eq_abs, norm_prod, nodeProduct, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [Real.norm_eq_abs, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, abs_mul,
    abs_inv, abs_of_nonneg (sub_nonneg.mpr (hv i)), div_eq_mul_inv, mul_comm]

theorem numerator_le (hp : ∀ j, 0 < a j) (hv : ∀ j, a j ≤ v)
    (hz : ∀ i, 0 ≤ z i) (j : Fin (n+1)) :
    (∏ k ∈ univ.erase j, (v-a k)) ≤ (denominator z).eval v := by
  have hv' := (hp j).trans_le (hv j)
  calc
    _ ≤ ∏ _k ∈ (univ : Finset (Fin (n+1))).erase j, v := by
      exact prod_le_prod (fun k _ => sub_nonneg.mpr (hv k))
        (fun k _ => sub_le_self _ (hp k).le)
    _ = ∏ _i : Fin n, v := by
      rw [prod_const, prod_const, card_erase_of_mem (mem_univ j)]
      simp
    _ ≤ (denominator z).eval v := by
      rw [denominator_eval]
      exact prod_le_prod (fun _ _ => hv'.le) (fun i _ => le_add_of_nonneg_right (hz i))

theorem coeff_bound (hp : ∀ j, 0 < a j) (hv : ∀ j, a j ≤ v)
    (hz : ∀ i, 0 ≤ z i) (j : Fin (n+1)) :
    |coeff a z v j| ≤ (denominator z).eval (a j) / nodeProduct a j := by
  have hv' := denominator_pos hz ((hp j).trans_le (hv j))
  have h := div_nonneg (denominator_pos hz (hp j)).le hv'.le
  have hd : 0 ≤ nodeProduct a j := prod_nonneg (fun _ _ => abs_nonneg _)
  rw [coeff, abs_mul, abs_of_nonneg h, basis_abs hv]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (numerator_le hp hv hz j) hd) h).trans_eq ?_
  rw [← mul_div_assoc, div_mul_cancel₀ _ hv'.ne']

theorem coeff_uniform (hp : ∀ j, 0 < a j) (hv : ∀ j, a j ≤ v)
    (hz : ∀ i, 0 ≤ z i) {d : ℝ} (hd : ∀ i, z i ≤ d) (j : Fin (n+1)) :
    |coeff a z v j| ≤ (a j+d)^n / nodeProduct a j := by
  refine (coeff_bound hp hv hz j).trans (div_le_div_of_nonneg_right ?_
    (prod_nonneg (fun _ _ => abs_nonneg _)))
  rw [denominator_eval]
  have h : (∏ _i : Fin n, (a j+d)) = (a j+d)^n := by simp
  rw [← h]
  exact prod_le_prod (fun i _ => add_nonneg (hp j).le (hz i))
    (fun i _ => add_le_add_right (hd i) _)

end PowerRecovery
