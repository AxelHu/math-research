module
public import CommutingLifts.JetNextEigen
public import CommutingLifts.JetTopNewton
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic.Ring

/-!
# The normalized Newton matrix intertwines the split and upper bidiagonal actions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Lift
open JetTop.Tensor
open Matrix
variable {r : ℕ} {K : Type*} [Field K]

def Q (u : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun l c => newton u c l / newton u c c

def shift (r : ℕ) (K : Type*) [Zero K] [One K] : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

variable {u : Fin r → K}

theorem diagonal_one (hu : Function.Injective u) (c : Fin r) :
    Q u c c = 1 := div_self ((newton_ne hu c c).mpr le_rfl)

theorem upper (hu : Function.Injective u) : (Q u).IsUpperTriangular := by
  intro i j h
  have e : newton u j i = 0 := by
    by_contra ne
    exact not_lt_of_ge ((newton_ne hu j i).mp ne) h
  exact (congrArg (· / newton u j j) e).trans (zero_div _)

theorem unimodular (hu : Function.Injective u) : (Q u).det = 1 := by
  rw [det_of_isUpperTriangular (upper hu)]
  simp [diagonal_one hu]

theorem invertible (hu : Function.Injective u) : IsUnit (Q u) := by
  rw [Matrix.isUnit_iff_isUnit_det, unimodular hu]
  exact isUnit_one

lemma next (u : Fin r → K) (i j c : Fin r) (adj : j.val = i.val+1) :
    Q u j c = (u c - u i) * Q u i c := by
  have e : Iio j = insert i (Iio i) := by
    ext l
    simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have t : newton u c j = (u c - u i) * newton u c i := by
    unfold newton
    rw [e, prod_insert (by simp)]
  simp only [Q, of_apply, t, mul_div_assoc]

theorem bidiagonal (hu : Function.Injective u) :
    (diagonal u + shift r K) * Q u = Q u * diagonal u := by
  ext i c
  rw [Matrix.add_mul, Matrix.add_apply, diagonal_mul, mul_diagonal]
  by_cases has : i.val + 1 < r
  · let j : Fin r := ⟨i.val + 1, has⟩
    rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ _)]
    · have adj : j.val = i.val + 1 := rfl
      rw [show shift r K i j = 1 from ite_eq_left adj, one_mul, next u _ _ _ adj]
      ring
    · intro l _ ne
      rw [show shift r K i l = 0 from ite_eq_right (show l.val ≠ i.val + 1 from fun h => ne (Fin.ext h)),
        zero_mul]
  · have e : (shift r K * Q u) i c = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro l _
      have hn : ¬ l.val = i.val + 1 := by omega
      rw [show shift r K i l = 0 from ite_eq_right hn, zero_mul]
    rw [e, add_zero]
    rcases lt_or_eq_of_le (show c ≤ i by omega) with lt | rfl
    · rw [show Q u i c = 0 from upper hu lt, zero_mul, mul_zero]
    · exact mul_comm _ _
end Lift

end JetNext

end
end CommutingLifts
