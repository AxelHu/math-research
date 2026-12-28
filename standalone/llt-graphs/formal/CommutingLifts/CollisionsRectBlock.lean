module
public import CommutingLifts.CollisionsRectCross

/-!
# Block-triangular reduction of each candidate multiplicity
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


def triangular (b : ℕ) (M : Matrix (Fin n) (Fin n) R) :=
  Matrix.of fun (i j : Fin n) => if j.val < b ∧ ¬i.val < b then 0 else M i j

theorem det_block (M : Matrix (Fin (b+r)) (Fin (b+r)) R) :
    (triangular b M).det = (M.submatrix (Fin.castAdd r) (Fin.castAdd r)).det *
      (M.submatrix (Fin.natAdd b) (Fin.natAdd b)).det := by
  let l := @Fin.castAdd b r
  let k := @Fin.natAdd r b
  have he : (triangular b M).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (M.submatrix l l) (M.submatrix l k) 0 (M.submatrix k k) := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [l,k,triangular]
  rw [← det_submatrix_equiv_self finSumFinEquiv,he,Matrix.det_fromBlocks_zero₂₁]

variable {a : ℕ}

theorem truncate (h : c ≤ a) {z : Fin (b+r) → ℕ} (hz : Antitone z) :
    schurCoeff z (poly b a (b+r) * poly d c (b+r)) =
      ((triangular b (powers X (rectangle b a (b+r)))).det *
        poly d c (b+r)).coeff (shifted z) := by
  rw [schurCoeff,poly_eq (Nat.le_add_right b r),← mul_assoc,delta_schur,← generic,
    Matrix.det_apply,Matrix.det_apply,sum_mul,sum_mul,MvPolynomial.coeff_sum,MvPolynomial.coeff_sum]
  apply sum_congr rfl
  intro σ _
  let M := powers (X (R := ℤ)) (rectangle b a (b+r))
  by_cases hs : cross b σ
  · have he : (∏ i, triangular b M (σ i) i) = 0 := by
      obtain ⟨i,hi⟩ := hs
      exact prod_eq_zero (mem_univ i) (by rw [triangular,Matrix.of_apply,ite_eq_left hi])
    rw [smul_mul_assoc,he,smul_zero,zero_mul,AddMonoidAlgebra.coeff_zero]
    change Perm.sign σ • ((∏ i, M (σ i) i) * poly d c (b+r)).coeff (shifted z) = _
    rw [no_cross h σ hs hz,smul_zero]
    rfl
  · have he (i) : triangular b M (σ i) i = M (σ i) i := by
      rw [triangular,Matrix.of_apply,ite_eq_right (fun hi => hs ⟨i,hi⟩)]
    simp only [M] at he
    simp only [he]

theorem delta_head (i : Fin b) :
    deltaVec (Fin.castAdd r i) = r + deltaVec i := by simp [deltaVec]; omega

theorem delta_tail (i : Fin r) :
    deltaVec (Fin.natAdd b i) = deltaVec i := by simp [deltaVec]; omega

theorem rect_block (x : Fin (b+r) → R) :
    (triangular b (powers x (rectangle b a (b+r)))).det =
      ((∏ i : Fin b, x (Fin.castAdd r i) ^ (a+r)) * (powers (x ∘ Fin.castAdd r) 0).det) *
        (powers (x ∘ Fin.natAdd b) 0).det := by
  rw [det_block,← Matrix.det_mul_row (fun i : Fin b => x (Fin.castAdd r i) ^ (a+r))]
  congr 1
  · apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [powers,Matrix.submatrix_apply,Matrix.of_apply,rect_entry,Fin.castAdd_lt,
      ite_true,delta_head,Pi.zero_apply,zero_add,Function.comp_apply,← pow_add,add_assoc]
  · apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp [powers,rect_entry,delta_tail]

end Rect

end Collisions

end
end CommutingLifts
