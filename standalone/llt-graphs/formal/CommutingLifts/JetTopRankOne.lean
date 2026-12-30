module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.NoncommRing

/-!
# The rank-one change of coordinates and its exact determinant degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

/-- Refactor a simple addition crossing a block boundary.
The scalar parameter may be absorbed in E. -/
theorem refactor {R : Type*} [Ring R] (E Y : R) (hy : Y * Y = 0)
    (he : E * Y * E = 0) :
    (1 + E) * (1 + Y) =
      (1 + Y - Y * E * Y) * (1 + E * Y + E - Y * E) := by
  have hye : Y * E * Y * E = 0 := by
    rw [mul_assoc Y E Y, mul_assoc Y (E*Y) E, he, mul_zero]
  have hyye : Y * E * Y * Y = 0 := by rw [mul_assoc, hy, mul_zero]
  have hl : Y * E * Y * (E * Y) = 0 := by rw [← mul_assoc, hye, zero_mul]
  have hr : Y * E * Y * (Y * E) = 0 := by rw [← mul_assoc, hyye, zero_mul]
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_one, one_mul, hl, hr, hye]
  rw [← mul_assoc Y Y E, hy, zero_mul]
  noncomm_ring

open Matrix
variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

theorem rank_one_affine (P : Matrix ι ι K) (u v : ι → K) :
    ∃ w : K, ∀ z : K,
      (P - replicateCol Unit (z • u) * replicateRow Unit v).det =
        P.det + z * w := by
  let D : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
    fromBlocks P 0 (replicateRow Unit v) 1
  let last : ι ⊕ Unit := Sum.inr ()
  let a : ι ⊕ Unit → K := fun i => D i last
  let b : ι ⊕ Unit → K := Sum.elim u (fun _ => 0)
  have he : ∀ z : K, fromBlocks P (replicateCol Unit (z • u)) (replicateRow Unit v) 1 =
      D.updateCol last (a + z • b) := by
    intro z
    ext i j
    cases j with
    | inl j =>
      rw [updateCol_ne (show Sum.inl j ≠ last by simp [last])]
      cases i <;> simp [D]
    | inr j =>
      cases j
      change _ = D.updateCol last _ i last
      rw [updateCol_self]
      cases i <;> simp [a, b, D, last]
  refine ⟨(D.updateCol last b).det, ?_⟩
  intro z
  rw [← det_fromBlocks_one₂₂, he, det_updateCol_add, det_updateCol_smul]
  have eq : D.updateCol last a = D := D.updateCol_eq_self last
  rw [eq]
  simp [D, det_fromBlocks_one₂₂]

theorem rank_one_preserve (P : Matrix ι ι K) (u : ι → K) (b : ι) (hb : u b = 0) :
    (P - replicateCol Unit u * replicateRow Unit (P b)).det = P.det := by
  let e : ι → K := fun j => if j = b then 1 else 0
  have row : replicateRow Unit (P b) = replicateRow Unit e * P := by
    ext i j
    simp [Matrix.mul_apply, e, ite_mul]
  rw [row, ← Matrix.mul_assoc, ← one_sub_mul, det_mul]
  have hdet : (1 - replicateCol Unit u * replicateRow Unit e).det = 1 := by
    rw [det_one_sub_mul_comm, det_unique]
    simp [Matrix.mul_apply, e, ite_mul, hb]
  rw [hdet, one_mul]

end JetTop

end
end CommutingLifts
