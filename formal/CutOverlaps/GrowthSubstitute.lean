import CutOverlaps.GrowthPolynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Homogeneous evaluation of a polynomial on a fraction
with a prescribed common denominator degree. The formula
also covers vanishing leading coefficients. -/

noncomputable section
open Polynomial
namespace CutOverlaps.Growth

def substitute (n : ℕ) (P U V : ℂ[X]) :=
  ∑ i ∈ Finset.range (n+1), C (P.coeff i)*U^i*V^(n-i)

variable {m n : ℕ} {P U V : ℂ[X]} {x y : ℂ}

theorem substitute_degree (P : ℂ[X]) (n : ℕ) (u : U.natDegree ≤ m) (v : V.natDegree ≤ m) :
    (substitute n P U V).natDegree ≤ n*m := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have small : (C (P.coeff i)*U^i).natDegree ≤ i*m :=
    natDegree_mul_le.trans (by
      rw [natDegree_C,zero_add]
      exact natDegree_pow_le_of_le _ u)
  have h := natDegree_mul_le_of_le small (natDegree_pow_le_of_le (n-i) v)
  rwa [←Nat.add_mul,Nat.add_sub_of_le le] at h

theorem substitute_value (size : P.natDegree ≤ n) (value : U.eval x = y*V.eval x) :
    (substitute n P U V).eval x = P.eval y * (V.eval x)^n := by
  rw [substitute,eval_finset_sum,eval_eq_sum_range' (Nat.lt_succ_of_le size),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_pow,value,mul_pow]
  calc
    _ = P.coeff i * y^i * ((V.eval x)^i*(V.eval x)^(n-i)) := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le le]

end CutOverlaps.Growth
