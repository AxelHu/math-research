module
public import CommutingLifts.CumulantsClearing

/-!
# An identity of polynomials with the original factorial and denominator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Series
open Degree Finset Polynomial
open scoped Classical

variable {s a d : ℕ}

open Restrictions
attribute [local instance] ChainWeight.partType

def mu (π : Part s) := (-1 : ℤ)^(blocks π - 1) * (blocks π - 1).factorial

variable {I : Type*} [Fintype I] (w : Part s → I → ℕ)

def numerator : ℤ[X] := ∑ π : Part s, mu π • ∑ i, X^(w π i)

def expand : Seq := (-1 : ℤ)^s • ∑ π : Part s, mu π • ∑ i, count s (w π i)

theorem expand_eq (d : ℕ) : expand w d = System.coefficient w d := by
  simp only [expand,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,System.coefficient,
    System.value,mu,count,Terms]

theorem clear_value (π : Part s) :
    clear s (∑ i, count s (w π i)) = (-1 : ℤ)^s • coeffs (∑ i, X^(w π i)) := by
  rw [map_sum,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => clear_monomial _ _

theorem cleared : clear s (expand w) = coeffs (numerator w) := by
  rw [expand,map_smul,map_sum,numerator,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [map_smul,map_smul,clear_value,smul_comm,smul_smul ((-1:ℤ)^s) ((-1:ℤ)^s),← mul_pow,neg_mul_neg,
    one_mul,one_pow,one_smul]

theorem identity {p : ℤ[X]} (h : ∀ d, p.coeff d = System.coefficient w d) :
    (X-1)^s * p = numerator w := by
  have he : coeffs p = expand w := funext fun d => (h d).trans (expand_eq w d).symm
  have hp := polynomial p s
  rw [he,cleared] at hp
  exact AddMonoidAlgebra.ext (Finsupp.ext fun n => congrFun hp n)

end Series

end Cumulants

end
end CommutingLifts
