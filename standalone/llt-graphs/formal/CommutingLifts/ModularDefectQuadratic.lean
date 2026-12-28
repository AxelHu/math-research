module
public import CommutingLifts.ModularDefectTelescoping
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Extracting the quadratic term at one detects a positive defect
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Polynomial Cumulants

def quadratic : ℤ[X] →+ ℤ where
  toFun p := (p.comp (X+1)).coeff 2
  map_zero' := by simp
  map_add' _ _ := by rw [Polynomial.add_comp,coeff_add]

theorem quadratic_product (p : ℤ[X]) : quadratic ((X-1)^2*p) = p.eval 1 := by
  change (((X-1)^2*p).comp (X+1)).coeff 2 = _
  rw [mul_comp,pow_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right]
  rw [show (2 : ℕ) = 2+0 from rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero,eval_comp]
  simp

theorem quadratic_mul_X {p : ℤ[X]} (h : Alternant.Positive 2 p) :
    quadratic (X*p) = quadratic p := by
  obtain ⟨q,rfl⟩ := h
  rw [mul_left_comm,quadratic_product,quadratic_product,eval_mul,eval_X,one_mul]

theorem nat_at_one (p : ℕ[X]) (h : p.eval 1 = 0) : p = 0 := by
  rw [eval_eq_sum,sum_def] at h
  simp only [one_pow,mul_one] at h
  ext i
  rw [coeff_zero]
  by_cases hi : i ∈ p.support
  · have e := single_le_sum (f := fun j => p.coeff j) (fun _ _ => Nat.zero_le _) hi
    omega
  exact notMem_support_iff.mp hi

theorem quadratic_zero {p : ℤ[X]} (h : Alternant.Positive 2 p) : quadratic p = 0 ↔ p = 0 := by
  constructor
  · obtain ⟨q,rfl⟩ := h
    rw [quadratic_product,eval_one_map]
    intro e
    have hq := nat_at_one q (by simpa using e)
    rw [hq,Polynomial.map_zero,mul_zero]
  intro e
  rw [e,map_zero]

end ModularDefect

end
end CommutingLifts
