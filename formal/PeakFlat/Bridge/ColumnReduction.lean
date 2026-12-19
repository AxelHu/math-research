import PeakFlat.Bridge.Hankel
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A unitriangular change of Hankel columns. All columns except the
first d become consecutive translates of a fixed recurrence residual. -/

noncomputable section
namespace PeakBridge
open Finset Matrix Module

theorem hadamard_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ) (hp : ∀ i, 0 ≤ B i) (h : ∀ j, ∑ i, |M i j|^2 ≤ (B j)^2) :
    |M.det| ≤ ∏ j, B j := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let x : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => M i j)
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  have hM : b.toBasis.toMatrix x = M := by
    ext i j
    rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr _ _ (x j) i
  have hd := (b.toBasis.orientation.volumeForm_robust' b x).symm.trans_le
    (b.toBasis.orientation.abs_volumeForm_apply_le x)
  rw [Basis.det_apply] at hd
  have hdM : |M.det| ≤ ∏ i, ‖x i‖ := by rw [← hM]; exact hd
  refine hdM.trans (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_))
  have hx : ‖x j‖^2 ≤ B j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [x,Real.norm_eq_abs]
    exact h j
  exact le_of_sq_le_sq hx (hp j)

def correction {d : ℕ} (c : Fin d → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if d ≤ j.val then
    ∑ k, if i.val = j.val-d+k.val then c k else 0
  else 0

theorem correction_vanish {d n : ℕ} (c : Fin d → ℝ) {i j : Fin n}
    (h : j ≤ i) : correction c n i j = 0 := by
  rw [correction,Matrix.of_apply]
  split_ifs
  · apply sum_eq_zero
    intro k _
    exact if_neg (by omega)
  · rfl

theorem correction_det {d : ℕ} (c : Fin d → ℝ) (n : ℕ) :
    (1 - correction c n).det = 1 := by
  have ht : (1 - correction c n).BlockTriangular id := by
    intro i j h
    change j < i at h
    rw [Matrix.sub_apply,Matrix.one_apply,if_neg h.ne',correction_vanish c h.le,sub_zero]
  rw [Matrix.det_of_upperTriangular ht]
  exact prod_eq_one (fun i _ => by
    rw [Matrix.sub_apply,Matrix.one_apply,if_pos rfl,correction_vanish c le_rfl,sub_zero])

def reduced {d : ℕ} (f : ℕ → ℝ) (c : Fin d → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  hankel f n * (1-correction c n)

theorem reduced_det {d : ℕ} (f : ℕ → ℝ) (c : Fin d → ℝ) (n : ℕ) :
    (reduced f c n).det = (hankel f n).det := by
  rw [reduced,Matrix.det_mul,correction_det,mul_one]

theorem reduced_short {d n : ℕ} (f : ℕ → ℝ) (c : Fin d → ℝ)
    (i j : Fin n) (hj : j.val < d) : reduced f c n i j = f (i.val+j.val) := by
  rw [reduced,mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_apply]
  simp only [correction,Matrix.of_apply,if_neg (not_le.mpr hj),mul_zero,sum_const_zero,sub_zero]
  rfl

theorem reduced_long {d n : ℕ} (f : ℕ → ℝ) (c : Fin d → ℝ)
    (i j : Fin n) (hj : d ≤ j.val) :
    reduced f c n i j = defect f c (i.val+(j.val-d)) := by
  rw [reduced,mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_apply]
  simp only [correction,Matrix.of_apply, if_pos hj, Finset.mul_sum]
  rw [sum_comm,defect,combine]
  congr 1
  · rw [hankel,Matrix.of_apply,show i.val+(j.val-d)+d=i.val+j.val by omega]
  · refine sum_congr rfl (fun k _ => ?_)
    let a : Fin n := ⟨j.val-d+k.val,by omega⟩
    rw [sum_eq_single a]
    · simp only [a,if_true,hankel,Matrix.of_apply,Nat.add_assoc]
    · intro b _ hba
      rw [if_neg (show b.val ≠ j.val-d+k.val from fun he => hba (Fin.ext he)),mul_zero]
    · simp

theorem integer_hankel_zero (a : ℕ → ℤ) (n : ℕ)
    (h : |(hankel (fun i => (a i:ℝ)) n).det| < 1) :
    (hankel (fun i => (a i:ℝ)) n).det = 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => a (i.val+j.val)
  have he : (M.det : ℝ) = (hankel (fun i => (a i:ℝ)) n).det := by
    rw [Int.cast_det]
    rfl
  rw [← he] at h ⊢
  have hi : |M.det| < 1 := by exact_mod_cast h
  have hz : M.det = 0 := by have he' := abs_lt.mp hi; omega
  rw [hz,Int.cast_zero]

end PeakBridge
