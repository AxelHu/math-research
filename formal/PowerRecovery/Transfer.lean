import PowerRecovery.Rounding
import PowerRecovery.Margin

/-! Pass from the scalar estimates to a uniform simultaneous bound
for the Lagrange weights. -/

noncomputable section
namespace PowerRecovery.Grid

open Real Finset

variable {n : ℕ} {D : ℝ}

theorem prod_fin_erase (j : Fin (n+1)) (f : ℕ → ℝ) :
    (∏ i ∈ univ.erase j, f i.val) = ∏ i ∈ (range (n+1)).erase j.val, f i := by
  let g (i : ℕ) := if i = j.val then (1 : ℝ) else f i
  have hx : g j.val = 1 := if_pos rfl
  calc
    _ = ∏ i ∈ univ.erase j, g i.val := by
      refine prod_congr rfl fun i hi => ?_
      exact (if_neg (show i.val ≠ j.val from fun h => (mem_erase.mp hi).1 (Fin.ext h))).symm
    _ = ∏ i : Fin (n+1), g i.val := by
      have h := prod_erase_mul univ (fun i => g i.val) (mem_univ j)
      dsimp only at h
      rwa [hx,mul_one] at h
    _ = ∏ i ∈ range (n+1), g i := Fin.prod_univ_eq_prod_range g _
    _ = ∏ i ∈ (range (n+1)).erase j.val, g i := by
      rw [← prod_erase_mul _ _ (mem_range.mpr j.isLt),hx,mul_one]
    _ = _ := prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1

theorem loss_pow (hn : 1 ≤ n) (j : ℕ) :
    exp (loss n j) ^ n = exp (t j ^ 2 / (2*n)) := by
  rw [← exp_nat_mul, loss]
  congr 1
  field_simp

theorem uniform_product (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (j : Fin (n+1)) :
    (nodes n D j + 2*D)^n * (∏ i ∈ univ.erase j, ideal j i.val) ≤
      nodeProduct (nodes n D) j * exp (t j ^ 2 / (2*n)) := by
  have hp : 0 < nodes n D j := param_pos _
  have hD' : 0 ≤ D := (Nat.cast_nonneg _).trans hD
  have h := prod_le_prod (s := univ.erase j)
    (fun i _ => mul_nonneg (by positivity : 0 ≤ nodes n D j+2*D) (ideal_nn j i.val))
    (fun i hi => rounded_factor hn hD (mem_erase.mp hi).1)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
    card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,Nat.add_sub_cancel,loss_pow hn] at h
  exact h

theorem injective_nodes (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) :
    Function.Injective (nodes n D) := by
  intro i j he
  by_contra hne
  have h := rounded_factor hn hD hne
  have hp : 0 < ideal j i := pos_of_mul_pos_right
    (lt_of_lt_of_le zero_lt_one (gap hn (Nat.le_of_lt_succ i.isLt)
      (show i.val ≠ j.val from fun e => hne (Fin.ext e)))) (by positivity)
  have hn' : 0 < nodes n D j := param_pos _
  have hd : 0 ≤ D := (Nat.cast_nonneg _).trans hD
  rw [he, sub_self, abs_zero,zero_mul] at h
  exact (by positivity : 0 < (nodes n D j + 2*D) * ideal j i).not_ge h

end PowerRecovery.Grid
