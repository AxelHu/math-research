module
public import CommutingLifts.OrbitalWebThreshold
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Top coefficients of a matrix determinant over any commutative ring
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
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem top (B : Matrix I I R[X]) (m : ℕ)
    (hb : ∀ i j, (B i j).natDegree ≤ m) :
    B.det.coeff (Fintype.card I * m) = (B.map (fun f => f.coeff m)).det := by
  rw [det_apply, finsetSum_coeff, det_apply]
  refine Finset.sum_congr rfl ?_
  intro g _
  have hprod := coeff_prod_of_natDegree_le univ (fun i => B (g i) i) m
    (fun i _ => hb _ _)
  rw [card_univ] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h
  · simpa only [h, one_smul, Matrix.map_apply] using hprod
  · simp only [h, Units.neg_smul, one_smul, coeff_neg, hprod, Matrix.map_apply]

/-- I + z F₀ + ... + z^m F_{m-1}. -/
def pencil (F : ℕ → Matrix I I R) (m : ℕ) : Matrix I I R[X] :=
  1 + ∑ t ∈ range m, (X : R[X])^(t+1) • (F t).map C

omit [Fintype I] in
theorem at_entry (F : ℕ → Matrix I I R) (m : ℕ) (i j : I) :
    pencil F m i j =
      C ((1 : Matrix I I R) i j) + ∑ t ∈ range m, C (F t i j) * X^(t+1) := by
  unfold pencil
  rw [Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · simp [Matrix.one_apply, apply_ite C]
  · refine Finset.sum_congr rfl ?_
    intro t _
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]

omit [Fintype I] in
theorem degree (F : ℕ → Matrix I I R) (m : ℕ) (i j : I) :
    (pencil F m i j).natDegree ≤ m := by
  rw [at_entry]
  apply natDegree_add_le_of_degree_le
  · simp
  · apply natDegree_sum_le_of_forall_le
    intro t ht
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    exact (natDegree_X_pow_le _).trans (mem_range.mp ht)

theorem coefficient (F : ℕ → Matrix I I R) (m : ℕ) :
    (pencil F (m+1)).det.coeff (Fintype.card I * (m+1)) = (F m).det := by
  rw [top _ _ (degree _ _)]
  congr 1
  ext i j
  rw [Matrix.map_apply, at_entry, coeff_add, finsetSum_coeff,
    coeff_C, ite_eq_right (by omega), zero_add, sum_eq_single m]
  · simp
  · intro t _ h
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · simp

end Resolvent

end OrbitalWeb

end
end CommutingLifts
