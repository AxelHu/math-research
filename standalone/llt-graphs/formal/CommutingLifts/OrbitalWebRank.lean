module
public import CommutingLifts.OrbitalWebResolvent
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Scheme-theoretic rank bound on the last power
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrbitalWeb

open Finset
open scoped Classical

namespace Resolvent
open Polynomial Matrix
variable {R : Type*} [CommRing R]
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def geom (A : Matrix I I R) (r : ℕ) : Matrix I I R[X] :=
   ∑ i ∈ range r, ((X : R[X]) • A.map C)^i

theorem geom_right (A : Matrix I I R) (r : ℕ) (ha : A^r = 0) :
    (1 - (X : R[X]) • A.map C) * geom A r = 1 := by
  unfold geom
  rw [mul_neg_geom_sum, smul_pow, ← Matrix.map_pow, ha, Matrix.map_zero _ (map_zero C),
    smul_zero, sub_zero]

omit [Fintype J] in
theorem sandwich_at (A : Matrix I I R)
    (U : Matrix J I R) (V : Matrix I J R) (r : ℕ) :
    pencil (fun i => U*A^i*V) r =
      1 + U.map C * (geom A r * ((X : R[X]) • V.map C)) := by
  unfold pencil geom
  rw [Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [smul_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, ← pow_succ, Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, Matrix.mul_assoc]

theorem det_compare (A : Matrix I I R) (U : Matrix J I R) (V : Matrix I J R)
    (r : ℕ) (ha : A^r = 0) (hd : (1 - (X : R[X]) • A.map C).det = 1) :
    (pencil (fun i => U*A^i*V) r).det =
      ((X : R[X]) • (V*U-A).map C + (1 : Matrix I I R).map C).det := by
  rw [sandwich_at, det_one_add_mul_comm]
  conv_lhs =>
    rw [← one_mul (Matrix.det _), ← hd, ← det_mul, Matrix.mul_add, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, geom_right _ _ ha,
      Matrix.one_mul, Matrix.smul_mul]
  rw [Matrix.map_sub _ (map_sub C), Matrix.map_mul, smul_sub,
    Matrix.map_one _ (map_zero C) (map_one C)]
  congr 1
  abel

theorem unipotent {P : Type*} [Fintype P] [LinearOrder P] (A : Matrix P P R)
    (h : ∀ i j, j ≤ i → A i j = 0) : (1 - (X : R[X]) • A.map C).det = 1 := by
  have ht : (1 - (X : R[X]) • A.map C).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    simp [hj.ne', h i j hj.le]
  rw [det_of_isUpperTriangular ht]
  apply prod_eq_one
  intro i _
  simp [h i i le_rfl]

theorem rank_bound {P : Type*} [Fintype P] [LinearOrder P] (A : Matrix P P R)
    (U : Matrix J P R) (V : Matrix P J R)
    (r : ℕ) (hu : ∀ i j, j ≤ i → A i j = 0)
    (ha : A^(r+1) = 0) (hs : Fintype.card P < Fintype.card J * (r+1)) :
    (U*A^r*V).det = 0 := by
  rw [← coefficient (fun i => U*A^i*V) r,
    det_compare _ _ _ _ ha (unipotent A hu)]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_det_X_add_C_le _ _).trans_lt hs)

end Resolvent

end OrbitalWeb

end
end CommutingLifts
