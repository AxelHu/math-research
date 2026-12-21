import CutOverlaps.HeightExact
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The divided difference of a polynomial is a polynomial
of one smaller degree. We include the value at the center
so that the estimates can be iterated on the same disk. -/

noncomputable section
open Polynomial
namespace CutOverlaps.Growth

def divide (P : ℂ[X]) (c : ℂ) := P /ₘ (X-C c)

theorem degree (P : ℂ[X]) (c : ℂ) : (divide P c).natDegree = P.natDegree-1 := by
  rw [divide,natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]

theorem divide_mul (P : ℂ[X]) (c x : ℂ) :
    (x-c)*(divide P c).eval x = P.eval x-P.eval c := by
  have eq := congrArg (eval x) (X_sub_C_mul_divByMonic_eq_sub_modByMonic P c)
  simpa only [divide,modByMonic_X_sub_C_eq_C_eval,eval_sub,eval_mul,eval_X,eval_C] using eq

theorem divide_value (P : ℂ[X]) (c x : ℂ) :
    (divide P c).eval x = dslope (fun z => P.eval z) c x := by
  by_cases eq : x = c
  · subst x
    rw [dslope_same,(P.hasDerivAt c).deriv]
    have h := congrArg (eval c) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative P c)
    simpa only [divide,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
      using h
  apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
  rw [divide_mul,Distortion.secant_mul]

end CutOverlaps.Growth
