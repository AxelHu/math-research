import EntropyIncrements.Chaos.Series
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian polynomial tests and exponential moments

The polynomials are evaluated at minus the noise. With this convention
the first posterior moment is exactly the score used by the upstream
Gaussian channel library.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
namespace Normal
open Polynomial

def moment (p : ℝ[X]) (s : ℝ) := ∫ x : ℝ, p.eval (-x) * exp (s*x) ∂std

theorem moment_int (p : ℝ[X]) (s : ℝ) :
    Integrable (fun x : ℝ => p.eval (-x) * exp (s*x)) std := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add,add_mul,Pi.add_def] using hp.add hq
  | monomial n a =>
    have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      (X := fun x : ℝ => x) (μ := std) (v := s) (by simp [std]) n
    apply (h.const_mul (a * (-1)^n)).congr
    filter_upwards with x
    rw [eval_monomial,← neg_one_mul x,mul_pow]
    ring

theorem moment_monomial (n : ℕ) (a s : ℝ) :
    moment (monomial n a) s = a * (-1)^n * ∫ x : ℝ, x^n * exp (s*x) ∂std := by
  rw [moment, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [eval_monomial,← neg_one_mul x,mul_pow]
  ring

theorem moment_add (p q : ℝ[X]) (s : ℝ) :
    moment (p+q) s = moment p s + moment q s := by
  rw [moment,moment,moment,← integral_add (moment_int p s) (moment_int q s)]
  simp only [eval_add,add_mul]

theorem moment_sub (p q : ℝ[X]) (s : ℝ) :
    moment (p-q) s = moment p s - moment q s := by
  rw [moment,moment,moment,← integral_sub (moment_int p s) (moment_int q s)]
  simp only [eval_sub,sub_mul]

theorem moment_scale (a : ℝ) (p : ℝ[X]) (s : ℝ) :
    moment (C a * p) s = a * moment p s := by
  simp only [moment,eval_mul,eval_C,mul_assoc,integral_const_mul]

theorem moment_deriv (p : ℝ[X]) (s : ℝ) :
    HasDerivAt (moment p) (-moment (X*p) s) s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add,moment_add,neg_add]
    exact (hp.add hq).congr_of_eventuallyEq (Eventually.of_forall (moment_add p q))
  | monomial n a =>
    have h := hasDerivAt_integral_pow_mul_exp_real (X := fun x : ℝ => x) (μ := std)
      (t := s) (by simp [std]) n
    rw [X_mul_monomial,moment_monomial]
    have d := (h.const_mul (a * (-1)^n)).congr_of_eventuallyEq
      (Eventually.of_forall (moment_monomial n a))
    convert d using 1
    rw [pow_succ]
    ring

theorem moment_zero (p : ℝ[X]) : moment p 0 = ∫ x : ℝ, p.eval (-x) ∂std := by
  simp [moment]

theorem polynomial_mem (p : ℝ[X]) : MemLp (fun x : ℝ => p.eval (-x)) 2 std := by
  have hc : Continuous (fun x : ℝ => p.eval (-x)) := p.continuous.comp continuous_neg
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  apply (moment_int (p^2) 0).congr
  filter_upwards with x
  rw [eval_pow,zero_mul,exp_zero,mul_one]

theorem polynomial_affine (p : ℝ[X]) (a b : ℝ) :
    MemLp (fun x : ℝ => p.eval (a*x+b)) 2 std := by
  have he (x : ℝ) : (p.comp (C (-a) * X + C b)).eval (-x) = p.eval (a*x+b) := by
    rw [eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,neg_mul_neg]
  rw [← funext he]
  exact polynomial_mem _

end Normal
end EntropySecondOrder
