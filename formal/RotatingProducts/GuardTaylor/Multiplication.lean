import RotatingProducts.GuardTaylor.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

/-! Clearing the structure constants of a finite extension. The generic
basis only has to be independent over the original polynomial ring.
The branch coefficients can lie in a larger field. -/

noncomputable section

namespace GuardTaylor

open Finset Matrix MvPolynomial

variable {ι R S F : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Multiplication by the element with numerator coefficients a, after
clearing one common denominator for the structure constants T. -/
def multiplyBy (T : ι → ι → ι → R) (a : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j => ∑ k, a k * T k i j

/-- The row of basis values intertwines the matrix with scalar
multiplication. This works for the generic basis and for a regular
branch of that basis after specialization. -/
theorem basis_row [CommRing S] (φ : R →+* S) (T : ι → ι → ι → R)
    (a : ι → R) (v : ι → S) (b : S)
    (h : ∀ k j, ∑ i, v i * φ (T k i j) = b * v k * v j) :
    v ᵥ* φ.mapMatrix (multiplyBy T a) = (b * (∑ k, v k * φ (a k))) • v := by
  funext j
  change (∑ i, v i * φ (∑ k, a k * T k i j)) =
    b * (∑ k, v k * φ (a k)) * v j
  simp only [map_sum, map_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  calc
    _ = φ (a k) * ∑ i, v i * φ (T k i j) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro i _
      ring
    _ = _ := by rw [h]; ring

/-- A nonzero generic eigenvalue and an independent row rule out a
polynomial kernel vector. -/
theorem eigen_det_ne_zero [IsDomain R] [Field F] (φ : R →+* F)
    (M : Matrix ι ι R) (v : ι → F) (r : F)
    (indep : ∀ w : ι → R, (∑ i, v i * φ (w i)) = 0 → w = 0)
    (hr : r ≠ 0) (he : v ᵥ* φ.mapMatrix M = r • v) : M.det ≠ 0 := by
  intro hd
  obtain ⟨x, hx, hmx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hzero : φ.mapMatrix M *ᵥ (fun i => φ (x i)) = 0 := by
    funext i
    have h := congrArg φ (congrFun hmx i)
    change φ (∑ j, M i j * x j) = φ 0 at h
    simp only [map_sum, map_mul, map_zero] at h
    exact h
  have hdot := dotProduct_mulVec v (φ.mapMatrix M) (fun i => φ (x i))
  rw [hzero, he] at hdot
  have hscaled : r * ∑ i, v i * φ (x i) = 0 := by
    simpa only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      sum_const_zero, mul_sum, mul_assoc] using hdot.symm
  exact hx (indep x ((mul_eq_zero.mp hscaled).resolve_left hr))

theorem multiplication_nonzero [IsDomain R] [Field F] (φ : R →+* F)
    (T : ι → ι → ι → R) (a : ι → R) (v : ι → F) (b : F)
    (indep : ∀ w : ι → R, (∑ i, v i * φ (w i)) = 0 → w = 0)
    (h : ∀ k j, ∑ i, v i * φ (T k i j) = b * v k * v j)
    (hb : b ≠ 0) (ha : a ≠ 0) : (multiplyBy T a).det ≠ 0 := by
  exact eigen_det_ne_zero φ _ _ _ indep (mul_ne_zero hb (mt (indep a) ha))
    (basis_row φ T a v b h)

variable {σ K : Type*} [Field K] {H D : ℕ}

omit [DecidableEq ι] in
theorem multiplication_height (T : ι → ι → ι → MvPolynomial σ K)
    (a : ι → MvPolynomial σ K) (ha : ∀ i, (a i).totalDegree ≤ H)
    (ht : ∀ i j k, (T i j k).totalDegree ≤ D) (i j : ι) :
    ((multiplyBy T a) i j).totalDegree ≤ H + D := by
  unfold multiplyBy
  rw [Matrix.of_apply]
  apply (totalDegree_finset_sum _ _).trans
  refine Finset.sup_le ?_
  intro k _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (ha _) (ht _ _ _))

end GuardTaylor
