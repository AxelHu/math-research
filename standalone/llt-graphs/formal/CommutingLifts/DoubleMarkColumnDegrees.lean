module
public import CommutingLifts.OrbitalWebRank

/-!
# Top determinant coefficients with a separate degree bound for each column
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace ColumnDegrees
open Polynomial Matrix
open OrbitalWeb.Resolvent

variable {R : Type*} [CommRing R] {I : Type*}

theorem product (s : Finset I) (f : I → R[X]) (b : I → ℕ)
    (hb : ∀ i, (f i).natDegree ≤ b i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (f i).coeff (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : (∏ j ∈ s, f j).natDegree ≤ ∑ j ∈ s, b j := by
      exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun j _ => hb j))
    rw [prod_insert hi, sum_insert hi, prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (hb i) hs, ih]

theorem determinant [Fintype I] [DecidableEq I] (B : Matrix I I R[X]) (b : I → ℕ)
    (hb : ∀ i j, (B i j).natDegree ≤ b j) :
    B.det.coeff (∑ j, b j) = (Matrix.of (fun i j => (B i j).coeff (b j))).det := by
  rw [det_apply, finsetSum_coeff, det_apply]
  refine Finset.sum_congr rfl ?_
  intro g _
  have hprod := product univ (fun j => B (g j) j) b (fun j => hb _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h
  · simpa only [h, one_smul, Matrix.of_apply] using hprod
  · simp only [h, Units.neg_smul, one_smul, coeff_neg, hprod, Matrix.of_apply]

theorem entry [DecidableEq I] (F : ℕ → Matrix I I R) (m t : ℕ) (ht : t < m) (i j : I) :
    (pencil F m i j).coeff (t + 1) = F t i j := by
  rw [at_entry, coeff_add, finsetSum_coeff, coeff_C, ite_eq_right (by omega), zero_add,
    sum_eq_single_of_mem t (mem_range.mpr ht)]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

theorem drop [DecidableEq I] (F : ℕ → Matrix I I R) (m : ℕ) (i j : I)
    (h : F m i j = 0) : (pencil F (m+1) i j).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro t ht
  by_cases e : t = m+1
  · rw [e, entry F _ _ (by omega), h]
  · apply coeff_eq_zero_of_natDegree_lt
    exact (OrbitalWeb.Resolvent.degree F (m+1) i j).trans_lt (by omega)

end ColumnDegrees

end DoubleMark

end
end CommutingLifts
