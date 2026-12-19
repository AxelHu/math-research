import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The highest possible term of a logarithmic Jacobian minor.
Each column is bounded by the leading exponent of the associated
polynomial, even when differentiation kills that particular term. -/
namespace MovingExceptions

open MvPolynomial MonomialOrder
open scoped MonomialOrder

variable {σ ι F : Type*} [CommRing F] (m : MonomialOrder σ)

theorem log_coeff (p : MvPolynomial σ F) (i : σ) (u : σ →₀ ℕ) :
    coeff u (X i * pderiv i p) = (u i : F) * coeff u p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial v a =>
    rw [X_mul_pderiv_monomial,coeff_smul,coeff_monomial]
    split
    · subst v
      exact nsmul_eq_mul _ _
    · simp
  | add p q hp hq =>
    rw [map_add,mul_add,coeff_add,hp,hq,coeff_add,mul_add]

theorem log_degree (p : MvPolynomial σ F) (i : σ) :
    m.degree (X i * pderiv i p) ≼[m] m.degree p := by
  apply m.degree_le_iff.mpr
  intro u hu
  apply m.le_degree
  rw [mem_support_iff,log_coeff] at hu
  exact mem_support_iff.mpr (right_ne_zero_of_mul hu)

theorem bounded_product_coeff (s : Finset ι) (p : ι → MvPolynomial σ F)
    (d : ι → σ →₀ ℕ) (hb : ∀ i, m.degree (p i) ≼[m] d i) :
    coeff (∑ i ∈ s, d i) (∏ i ∈ s, p i) = ∏ i ∈ s, coeff (d i) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha]
    have hs : m.degree (∏ i ∈ s, p i) ≼[m] ∑ i ∈ s, d i := by
      apply (degree_prod_le (m := m)).trans
      rw [map_sum,map_sum]
      exact Finset.sum_le_sum (fun i _ => hb i)
    rw [coeff_mul_of_add_of_degree_le (hb a) hs,ih]

variable [Fintype ι] [DecidableEq ι]

theorem bounded_det_coeff (P : Matrix ι ι (MvPolynomial σ F)) (d : ι → σ →₀ ℕ)
    (hb : ∀ i j, m.degree (P i j) ≼[m] d j) :
    coeff (∑ j, d j) P.det = (Matrix.of fun i j => coeff (d j) (P i j)).det := by
  rw [Matrix.det_apply,Matrix.det_apply,coeff_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Units.smul_def,Units.smul_def]
  have hz (n : ℤ) (q : MvPolynomial σ F) :
      coeff (∑ j, d j) (n • q) = n • coeff (∑ j, d j) q :=
    map_zsmul (coeffAddMonoidHom (∑ j, d j)) n q
  rw [hz,bounded_product_coeff m _ (fun j => P (e j) j) d (fun j => hb (e j) j)]
  rfl

theorem log_det_coeff (p : ι → MvPolynomial σ F) (c : ι → σ) :
    coeff (∑ j, m.degree (p j)) (Matrix.of fun i j => X (c i) * pderiv (c i) (p j)).det =
    (Matrix.of fun i j => (m.degree (p j) (c i) : F) * m.leadingCoeff (p j)).det := by
  let M : Matrix ι ι (MvPolynomial σ F) :=
    Matrix.of fun i j => X (c i) * pderiv (c i) (p j)
  have hb (i j : ι) : m.degree (M i j) ≼[m] m.degree (p j) := by
    simp only [M,Matrix.of_apply]
    exact log_degree m (p j) (c i)
  refine (bounded_det_coeff m M (fun j => m.degree (p j)) hb).trans ?_
  simp only [M,Matrix.of_apply,log_coeff]
  rfl

end MovingExceptions
