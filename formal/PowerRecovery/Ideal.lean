import PowerRecovery.Envelope
import PowerRecovery.Decay

/-! Exact products on the square grid with its zero replaced by 1/2. -/

noncomputable section
namespace PowerRecovery.Grid

open Finset Real

def ideal (j i : ℕ) := |t i ^ 2 - t j ^ 2| / t i ^ 2

theorem ideal_nn (j i : ℕ) : 0 ≤ ideal j i := div_nonneg (abs_nonneg _) (sq_nonneg _)

theorem ideal_zero (n : ℕ) :
    1/2 ≤ ∏ i ∈ (range (n+1)).erase 0, ideal 0 i := by
  let g (i : ℕ) := if i = 0 then (1 : ℝ) else ideal 0 i
  have h : (∏ i ∈ (range (n+1)).erase 0, ideal 0 i) =
      ∏ i ∈ (range (n+1)).erase 0, g i := by
    exact prod_congr rfl fun i hi => (if_neg (mem_erase.mp hi).1).symm
  have h0 : g 0 = 1 := if_pos rfl
  have e := prod_erase_mul (range (n+1)) g (mem_range.mpr (Nat.succ_pos n))
  rw [h0,mul_one,prod_range_succ',h0,mul_one] at e
  rw [h,e]
  refine (half_product n).trans_eq (prod_congr rfl fun i _ => ?_)
  simp only [g, Nat.succ_ne_zero, ↓reduceIte, ideal, t_succ, t_zero]
  rw [abs_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) i] : 0 ≤ ((i : ℝ)+1)^2-(1/2)^2)]
  field_simp
  ring

theorem t_product (n : ℕ) :
    (∏ i ∈ range (n+1), t i ^ 2) = fac n ^ 2 / 4 := by
  rw [prod_range_succ']
  simp only [t_zero, t_succ, ← prod_pow, fac]
  ring

theorem t_erase {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    (∏ i ∈ (range (n+1)).erase j, t i ^ 2) * (j : ℝ)^2 = fac n ^ 2 / 4 := by
  have h := prod_erase_mul (range (n+1)) (fun i => t i ^ 2)
    (mem_range.mpr (Nat.lt_succ_of_le hn))
  dsimp only at h
  rw [show t j = j from if_neg (by omega), t_product] at h
  exact h

end PowerRecovery.Grid
