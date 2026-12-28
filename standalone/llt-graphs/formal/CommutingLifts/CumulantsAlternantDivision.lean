module
public import CommutingLifts.CumulantsBialternant
public import CommutingLifts.CumulantsColors
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Divisibility by the Vandermonde over the integers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Finset MvPolynomial
open scoped Classical
variable {n : ℕ} {R : Type*} [CommRing R]

theorem every_difference (b : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    X j - X i ∣ alternant R b := by
  let M := Matrix.of fun k l => (X l : MvPolynomial (Fin n) R)^b k
  change X j - X i ∣ M.det
  rw [Differences.criterion,AlgHom.map_det]
  refine Matrix.det_zero_of_column_eq h.ne fun k => ?_
  change Differences.merge j i ((X i : MvPolynomial (Fin n) R)^b k) =
    Differences.merge j i (X j ^ b k)
  simp only [map_pow,Differences.apply_X,ite_eq_right h.ne,ite_true]

/-- The determinant of increasing powers divides every alternant over ℤ. -/
theorem product_divides (b : Fin n → ℕ) :
    (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).det ∣ alternant ℤ b := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_dvd_of_isRelPrime
  · intro i _ k _ h
    apply IsRelPrime.prod_left
    intro j hj
    apply IsRelPrime.prod_right
    intro l hl
    have e := mem_Ioi.mp hj
    have f := mem_Ioi.mp hl
    apply Differences.separate _ _ _ _ e.ne' f.ne'
    · exact fun u => h (congrArg Prod.snd u)
    · intro u
      have he : j = k := congrArg Prod.fst u
      have hf : i = l := congrArg Prod.snd u
      rw [he,hf] at e
      exact lt_asymm e f
  · intro i _
    apply Finset.prod_dvd_of_isRelPrime
    · intro j hj k hk h
      exact Differences.separate _ _ _ _ (mem_Ioi.mp hj).ne' (mem_Ioi.mp hk).ne'
        (fun u => h (congrArg Prod.fst u)) (fun u => (mem_Ioi.mp hj).ne' (congrArg Prod.fst u))
    · exact fun j hj => every_difference _ (mem_Ioi.mp hj)

theorem delta_divides (a : Fin n → ℕ) : vandermonde ℤ n ∣ minor ℤ a := by
  let M := Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)
  have he : vandermonde ℤ n = (M.transpose.submatrix Fin.revPerm id).det := by
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    change (X j : MvPolynomial (Fin n) ℤ)^deltaVec i = X j ^ i.rev.val
    rw [show i.rev.val = deltaVec i by unfold deltaVec; simp; omega]
  rw [he,Matrix.det_permute,Matrix.det_transpose]
  have hu : IsUnit (↑(Equiv.Perm.sign (@Fin.revPerm n)) : ℤ) := Units.isUnit _
  refine dvd_trans ?_ (product_divides _)
  conv_rhs => rw [← one_mul (Matrix.det M)]
  exact mul_dvd_mul (IsUnit.dvd (hu.map (Int.castRingHom (MvPolynomial (Fin n) ℤ)))) dvd_rfl

end Alternant

end Cumulants

end
end CommutingLifts
