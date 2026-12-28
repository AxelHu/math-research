module
public import CommutingLifts.CumulantsSize
public import Mathlib.Tactic.Ring

/-!
# Row elimination and a division-free geometric sum for Schur branching
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


/-- Simultaneous elimination using the following row, in descending power order. -/
theorem row_difference (A B : Matrix (Fin (n+1)) (Fin (n+1)) R) (t : Fin n → R)
    (hl : ∀ j, A (Fin.last n) j = B (Fin.last n) j)
    (hs : ∀ (i : Fin n) j, B i.castSucc j = A i.castSucc j - t i * A i.succ j) :
    A.det = B.det := by
  rw [← det_submatrix_equiv_self Fin.revPerm A,← det_submatrix_equiv_self Fin.revPerm B]
  apply det_eq_of_forall_row_eq_smul_add_pred (t ∘ Fin.rev)
  · intro j
    simp only [Matrix.submatrix_apply,Fin.revPerm_apply,Fin.rev_zero,hl]
  · intro i j
    simp only [Matrix.submatrix_apply,Fin.revPerm_apply,Fin.rev_castSucc,Fin.rev_succ,
      Function.comp_apply,hs,sub_add_cancel]

theorem last_column (B : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (hz : ∀ i : Fin n, B i.castSucc (Fin.last n) = 0) :
    B.det = B (Fin.last n) (Fin.last n) * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column B (Fin.last n),sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
  · rw [Fin.succAbove_last,pow_add,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  · intro j _ hj
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    rw [hz,mul_zero,zero_mul]

/-- Multilinearity in all rows with independent, finite summation ranges. -/
theorem row_sums (s : Fin n → Finset ℕ) (A : Fin n → Fin n → ℕ → R) :
    (Matrix.of fun i j => ∑ k ∈ s i, A i j k).det =
      ∑ v ∈ Fintype.piFinset s, (Matrix.of fun i j => A i j (v i)).det := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  simp_rw [Matrix.transpose_apply,Matrix.of_apply]
  simp_rw [Finset.prod_univ_sum s,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← Matrix.det_transpose,Matrix.det_apply']
  rfl

theorem divided_power (x y : R) {l u : ℕ} (h : l ≤ u) (m : ℕ) :
    x^(u+m+1) - y^(u-l+1) * x^(l+m) =
    (x-y) * ∑ k ∈ Icc l u, y^(u-k) * x^(k+m) := by
  induction u, h using Nat.le_induction with
  | base => simp [pow_succ',sub_mul]
  | succ u h ih =>
    rw [sum_Icc_succ_top (Nat.le_succ_of_le h)]
    have he : (∑ k ∈ Icc l u, y^(u+1-k) * x^(k+m)) =
        y * ∑ k ∈ Icc l u, y^(u-k) * x^(k+m) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have := (mem_Icc.mp hk).2
      rw [show u+1-k = u-k+1 by omega,pow_succ',mul_assoc]
    rw [he,Nat.sub_self,pow_zero,one_mul,mul_add,mul_left_comm (x-y) y,← ih,
      show u+1-l+1 = u-l+1+1 by omega,show u+1+m = u+m+1 by omega,
      pow_succ' y (u-l+1),pow_succ' x (u+m+1)]
    ring

end Rect

end Collisions

end
end CommutingLifts
