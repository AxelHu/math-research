module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The leading matrix of a polynomial resolvent
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The numerator after multiplying the resolvent of A by its determinant. -/
def numerator (A W : Matrix ι ι R) : Matrix ι ι R[X] :=
  A.charmatrix.adjugate * W.map C

theorem pencil_mul (A W : Matrix ι ι R) :
    A.charmatrix * numerator A W = A.charpoly • W.map C := by
  rw [numerator, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  rfl

/-- The recurrence works over rings with zero divisors. -/
theorem descend_coeff (A W : Matrix ι ι R) (i j : ι) (k : ℕ)
    (hk : ∀ u, (numerator A W u j).coeff (k + 1) = 0) :
    (numerator A W i j).coeff k = A.charpoly.coeff (k + 1) * W i j := by
  have h := congrArg (fun M : Matrix ι ι R[X] => (M i j).coeff (k+1)) (pencil_mul A W)
  simp only [charmatrix, Matrix.sub_mul, Matrix.sub_apply, Matrix.scalar_apply,
    diagonal_mul, RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    coeff_sub, coeff_X_mul, coeff_mul_C] at h
  simpa only [Matrix.mul_apply, Matrix.map_apply, finsetSum_coeff, coeff_C_mul, hk, mul_zero,
    Finset.sum_const_zero, sub_zero] using h

theorem numerator_degree [Nontrivial R] (A W : Matrix ι ι R) (i j : ι) :
    (numerator A W i j).natDegree ≤ Fintype.card ι - 1 := by
  let D := Finset.univ.sup fun u => (numerator A W u j).natDegree
  have h (k : ℕ) (hk : Fintype.card ι ≤ k) (u : ι) :
      (numerator A W u j).coeff k = 0 := by
    by_cases hd : D < k
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (Finset.le_sup (f := fun u => (numerator A W u j).natDegree) (Finset.mem_univ u)) hd)
    have step (l : ℕ) (hl : l ≤ D + 1) (hl' : Fintype.card ι ≤ l) (v : ι) :
        (numerator A W v j).coeff l = 0 := by
      induction hl using Nat.decreasingInduction generalizing v with
      | self =>
        exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le
          (Finset.le_sup (f := fun u => (numerator A W u j).natDegree) (Finset.mem_univ v)))
      | of_succ l _ ih =>
        rw [descend_coeff A W v j l (ih (by omega)), coeff_eq_zero_of_natDegree_lt
          (by rw [charpoly_natDegree_eq_dim]; omega : A.charpoly.natDegree < l + 1), zero_mul]
    exact step k (by omega) hk u
  exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => h k (by omega) i

theorem numerator_head [Nontrivial R] (A W : Matrix ι ι R) (i j : ι) :
    (numerator A W i j).coeff (Fintype.card ι - 1) = W i j := by
  rw [descend_coeff A W i j _ (fun u =>
       coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (numerator_degree A W u j)))]
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Nat.sub_add_cancel hn, ← charpoly_natDegree_eq_dim A, A.charpoly_monic.coeff_natDegree,
    one_mul]

theorem det_degree (T : Matrix ι ι R[X]) (d : ℕ)
    (h : ∀ i j, (T i j).natDegree ≤ d) :
    T.det.natDegree ≤ Fintype.card ι * d := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h (σ j) j)

theorem det_head (T : Matrix ι ι R[X]) (d : ℕ)
    (h : ∀ i j, (T i j).natDegree ≤ d) :
    T.det.coeff (Fintype.card ι * d) = (T.map fun p => p.coeff d).det := by
  rw [det_apply, finsetSum_coeff, det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply]
  congr 1
  exact coeff_prod_of_natDegree_le Finset.univ (fun i => T (σ i) i) d (fun i _ => h _ _)

end Plane

end
end CommutingLifts
