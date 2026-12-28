module
public import CommutingLifts.CollisionsElementary

/-!
# Small vertical strips directly from the alternating determinant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Equiv Finset MvPolynomial
open scoped Classical

namespace Four

variable {R : Type*} [CommRing R] {n b : ℕ}



def raiseRow (a : Fin n → ℕ) (k : ℕ) (i : Fin n) :=
  a i + if i.val = k then 1 else 0

def antisym (a : Fin n → ℕ) :
    MvPolynomial (Fin n) R →+ MvPolynomial (Fin n) R where
  toFun := fun f => ∑ σ : Perm (Fin n), sign σ •
    ((∏ i, X i ^ (shifted a (σ i))) * rename σ.symm f)
  map_zero' := by simp
  map_add' := by intros; simp only [map_add,mul_add,smul_add,sum_add_distrib]

theorem antisym_eq (a : Fin n → ℕ) {f : MvPolynomial (Fin n) R} (h : Symmetric f) :
    antisym a f = minor R a * f := by
  simp only [antisym,AddMonoidHom.coe_mk,ZeroHom.coe_mk,minor,expansion,sum_mul,
    ← prod_powers,Function.comp_apply,smul_mul_assoc]
  apply sum_congr rfl
  intro σ _
  rw [h σ.symm]

theorem antisym_one (a : Fin n → ℕ) :
    antisym a 1 = minor R a := by
  rw [antisym_eq a (fun _ => map_one _),mul_one]

theorem antisym_step (a : Fin n → ℕ) (i : Fin n) (f : MvPolynomial (Fin n) R) :
    antisym a (X i * f) = antisym (raiseRow a i.val) f := by
  apply sum_congr rfl
  intro σ _
  rw [map_mul,rename_X,← mul_assoc]
  have he (j : Fin n) : shifted (raiseRow a i.val) (σ j) =
      shifted a (σ j) + (if j = σ.symm i then 1 else 0) := by
    simp only [shifted,exponent,raiseRow,← Fin.ext_iff,Equiv.eq_symm_apply]
    omega
  simp only [he,pow_add,prod_mul_distrib]
  have hx : (∏ j, (X j : MvPolynomial (Fin n) R) ^
      (if j = σ.symm i then (1 : ℕ) else 0)) = X (σ.symm i) := by
    rw [prod_eq_single_of_mem (σ.symm i) (mem_univ _)]
    · simp
    · intro j _ hj
      simp [hj]
  rw [hx]

theorem antisym_X (a : Fin n → ℕ) (i : Fin n) :
    antisym a (X i) = minor R (raiseRow a i.val) := by
  rw [← antisym_one,← antisym_step,mul_one]

theorem column_sym [IsDomain R] (b n : ℕ) : Symmetric (column R b n) := by
  rw [column,lit]
  split
  · exact schur_symmetric _
  exact fun _ => map_zero _

theorem add_box [IsDomain R] (a : Fin n → ℕ) :
    schurPoly R a * column R 1 n =
      ∑ i : Fin n, schurPoly R (raiseRow a i.val) := by
  apply mul_left_cancel₀ (delta_ne n)
  rw [← mul_assoc,delta_schur,← antisym_eq a (column_sym _ _),
    ← e1,first,map_sum,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => (antisym_X _ _).trans (delta_schur _).symm

theorem add_two [IsDomain R] (a : Fin n → ℕ) :
    schurPoly R a * column R 2 n =
      ∑ j : Fin n, ∑ i : Fin n, if j < i then
        schurPoly R (raiseRow (raiseRow a j.val) i.val) else 0 := by
  apply mul_left_cancel₀ (delta_ne n)
  rw [← mul_assoc,delta_schur,← antisym_eq a (column_sym _ _),← e2,second,map_sum,
    Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [incoming,Finset.mul_sum,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [antisym_step,antisym_step,inversion]
  split_ifs <;> simp [antisym_one,delta_schur]

theorem repeated [IsDomain R] (a : Fin n → ℕ) {i j : Fin n}
    (hs : i.val + 1 = j.val) (he : a i + 1 = a j) :
    schurPoly R a = 0 := by
  apply mul_left_cancel₀ (delta_ne n)
  rw [mul_zero,delta_schur,minor,alternant]
  apply Matrix.det_zero_of_row_eq (show i ≠ j by omega)
  funext k
  have hh : shifted a i = shifted a j := by
    simp only [shifted,exponent,deltaVec]
    omega
  simp only [Matrix.of_apply,hh]

end Four

end Collisions

end
end CommutingLifts
