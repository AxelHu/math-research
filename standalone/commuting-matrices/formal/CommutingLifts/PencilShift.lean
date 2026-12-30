module
public import CommutingLifts.PencilMinor

/-!
# Shifting columns by the third generator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pencil_shift (A W : Matrix ι ι R) :
    numerator A (A * W) = (X : R[X]) • numerator A W + (-A.charpoly) • W.map C := by
  have h := A.charmatrix.adjugate_mul
  have hx : A.charmatrix.adjugate * A.map C =
      (X : R[X]) • A.charmatrix.adjugate - A.charpoly • (1 : Matrix ι ι R[X]) := by
    apply eq_sub_iff_add_eq.mpr
    rw [show A.charpoly = A.charmatrix.det from rfl, ← h]
    rw [← Matrix.mul_add]
    have hs : A.map C + A.charmatrix = (X : R[X]) • (1 : Matrix ι ι R[X]) := by
      rw [charmatrix, RingHom.mapMatrix_apply, add_sub_cancel,
        Matrix.scalar_apply, smul_one_eq_diagonal]
    rw [hs, Matrix.mul_smul, Matrix.mul_one]
  rw [numerator, Matrix.map_mul, ← Matrix.mul_assoc, hx, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, neg_smul, ← sub_eq_add_neg, numerator]

omit [Fintype ι] [DecidableEq ι] in
private theorem laplace {m : ℕ} (T : Matrix (Fin (m+1)) (Fin (m+1)) R)
    (p : R) (j : Fin (m+1)) (e : Fin (m+1) → R)
    (h : ∀ i : Fin (m+1), p ^ (m - 1) ∣ (T.submatrix i.succAbove j.succAbove).det) :
    p ^ m ∣ (-p) * (T.updateCol j e).det := by
  rw [neg_mul, dvd_neg, det_succ_column _ j, Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  rw [submatrix_updateCol_succAbove, mul_left_comm]
  apply dvd_mul_of_dvd_right
  exact dvd_trans (pow_dvd_pow p (show m ≤ 1 + (m - 1) by omega))
    (by rw [pow_add, pow_one]; exact mul_dvd_mul_left p (h i))

variable {α : Type*}

/-- The initial family can be arbitrary. We need the divisibility for its
unshifted minors, and then all column shifts by powers of A are free. -/
theorem shifted (A : Matrix ι ι R) (F : α → Matrix ι ι R)
    (h : ∀ (m : ℕ) (u v : Fin m → ι) (f : Fin m → α),
      A.charpoly ^ (m - 1) ∣ (columns u v fun j => numerator A (F (f j))).det)
    (m : ℕ) (u v : Fin m → ι) (f : Fin m → α) (a : Fin m → ℕ) :
    A.charpoly ^ (m - 1) ∣
      (columns u v fun j => numerator A (A ^ a j * F (f j))).det := by
  induction m with
  | zero => simp
  | succ m outer =>
    rw [Nat.succ_sub_one]
    generalize hw : ∑ j, a j = w
    induction w using Nat.strong_induction_on generalizing a with
    | ind w inner =>
      by_cases ha : ∀ j, a j = 0
      · simpa only [ha, pow_zero, Matrix.one_mul, Nat.succ_sub_one] using h (m+1) u v f
      push Not at ha
      obtain ⟨j, hj⟩ := ha
      let b := Function.update a j (a j - 1)
      have hb : ∑ k, b k < w := by
        rw [← hw]
        apply Finset.sum_lt_sum
        · intro k _
          by_cases hkj : k = j
          · subst k; simp [b]
          · simp [b, hkj]
        · exact ⟨j, Finset.mem_univ _, by simp [b]; omega⟩
      let W := fun k => A ^ b k * F (f k)
      let T := columns u v fun k => numerator A (W k)
      let e := fun i => C (W j (u i) (v i))
      have he : (columns u v fun k => numerator A (A ^ a k * F (f k))) =
          T.updateCol j ((X : R[X]) • (fun i => T i j) + (-A.charpoly) • e) := by
        ext i k
        by_cases hk : k = j
        · subst k
          have heq : A ^ a j * F (f j) = A * W j := by
            dsimp [W, b]
            rw [← Matrix.mul_assoc, ← pow_succ', Function.update_self, Nat.sub_add_cancel (by omega : 1 ≤ a j)]
          rw [columns_apply, heq, pencil_shift, updateCol_self]
          rfl
        · rw [updateCol_ne hk]
          simp only [T, columns_apply, W, b, Function.update_of_ne hk]
      rw [he, det_updateCol_add, det_updateCol_smul, updateCol_eq_self, det_updateCol_smul]
      apply dvd_add
      · exact dvd_mul_of_dvd_right (inner _ hb b rfl) _
      · apply laplace
        intro i
        exact outer (u ∘ i.succAbove) (v ∘ i.succAbove) (f ∘ j.succAbove)
          (b ∘ j.succAbove)

end Plane

end
end CommutingLifts
