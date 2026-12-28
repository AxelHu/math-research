module
public import CommutingLifts.CollisionsRowWeight

/-!
# The two-letter bialternant extracts a single Tom exponent
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical
universe u

namespace Rows
open Split Bridge

attribute [local instance high] regionEq

variable {V T : Type u} {C : Type*} [LinearOrder V] [LinearOrder T] [LinearOrder C]
    [Fintype V] [Fintype T] [Fintype C] {g : Grid V C T} {i : T} {s m n a b j : ℕ}

variable (H : Horizontal g) (d : Edge T)

namespace Pair


open MvPolynomial

theorem det_two (R : Type*) [CommRing R] :
    vandermonde R 2 = MvPolynomial.X 0 - MvPolynomial.X 1 := by
  rw [vandermonde,alternant,Matrix.det_fin_two]
  simp [deltaVec]

theorem first_row (z : Fin 2 → ℕ) :
    shifted z = Finsupp.single 0 1 + expVec z := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [shifted,deltaVec,add_comm]

theorem next_row (z : Fin 2 → ℕ) (h : z 1 ≠ 0) :
    shifted z = Finsupp.single 1 1 + expVec ![z 0+1,z 1-1] := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [shifted,deltaVec]
  omega

theorem second_row {R : Type*} [CommRing R] (z : Fin 2 → ℕ)
    (P : MvPolynomial (Fin 2) R) :
    (MvPolynomial.X 1 * P).coeff (shifted z) =
      if z 1 = 0 then 0 else P.coeff (expVec ![z 0+1,z 1-1]) := by
  split
  · rename_i h
    rw [coeff_X_mul']
    simp [shifted,deltaVec,h]
  · rename_i h
    rw [next_row z h,MvPolynomial.coeff_X_mul]

theorem two_coeff {R : Type*} [CommRing R] (z : Fin 2 → ℕ)
    (P : MvPolynomial (Fin 2) R) :
    schurCoeff z P = P.coeff (expVec z) -
      if z 1 = 0 then 0 else P.coeff (expVec ![z 0+1,z 1-1]) := by
  rw [schurCoeff,det_two,sub_mul,AddMonoidAlgebra.coeff_sub,sub_apply,second_row,
    first_row,MvPolynomial.coeff_X_mul]

variable (D : g.Setting s)

/-- With two letters the successive binary sums telescope. -/
theorem pair_two (z : Fin 2 → ℕ) (hz : z 0 + z 1 = degree H d) (hj : z 1 ≤ cap H d) :
    schurCoeff z (D.llt (pair d) 2) = Polynomial.X ^ min (mass H d) (z 1) := by
  rw [two_coeff,binary_coefficient H d D z hz hj,sum_range_succ]
  split
  · rename_i h
    rw [h,range_zero,sum_empty,zero_add,sub_zero]
  rename_i h
  have he : (![z 0+1,z 1-1] : Fin 2 → ℕ) 0 + ![z 0+1,z 1-1] 1 = degree H d := by
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    omega
  have hh : (![z 0+1,z 1-1] : Fin 2 → ℕ) 1 ≤ cap H d := by
    change z 1-1 ≤ _
    omega
  rw [binary_coefficient H d D _ he hh,Matrix.cons_val_one,Matrix.cons_val_zero,
    Nat.sub_add_cancel (by omega : 1 ≤ z 1),add_sub_cancel_left]

end Pair
end Rows

end Collisions

end
end CommutingLifts
