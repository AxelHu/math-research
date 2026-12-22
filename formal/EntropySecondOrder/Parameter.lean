import EntropySecondOrder.Riccati
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Differentiation in the parameter and pointwise domination
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Contraction

variable [FiniteDimensional ℝ E] {K : E →L[ℝ] E} {r : ℝ}

def curve (K : E →L[ℝ] E) (s : ℝ) := adjust K (exp (-2*s))

omit [FiniteDimensional ℝ E] in
@[simp] theorem curve_zero (K : E →L[ℝ] E) : curve K 0 = K := by
  simp [curve,adjust_one]

theorem curve_deriv (h : Contraction K) (s : ℝ) :
    HasDerivAt (curve K) ((-2:ℝ) • (curve K s - curve K s * curve K s)) s := by
  let p := fun x : ℝ => exp (-2*x)
  have dp : HasDerivAt p (-2*p s) s := by
    simpa only [mul_one, one_mul, mul_comm, p] using (((hasDerivAt_id' s).const_mul (-2)).exp)
  have hd : HasDerivAt (fun u => pencil K (p u)) ((-2*p s) • K) s := by
    simpa only [zero_sub,neg_smul,neg_neg] using
      (hasDerivAt_const s (1 : E →L[ℝ] E)).sub
        ((dp.const_sub 1).smul_const K)
  have hi := inverse_deriv hd (h.isUnit (exp_pos _))
  have hm := dp.smul ((hasDerivAt_const s K).mul hi)
  convert hm using 1
  conv => rhs; rw [add_comm]
  change (-2:ℝ) • (adjust K (p s) - adjust K (p s) * adjust K (p s)) =
    (-2*p s) • (K * resolvent K (p s)) +
    p s • (0 * resolvent K (p s) +
      K * -(resolvent K (p s) * ((-2*p s) • K) * resolvent K (p s)))
  simp only [adjust,zero_mul,zero_add,mul_neg,neg_mul,
    smul_mul_assoc,mul_smul_comm,mul_assoc]
  module

theorem curve_contra (h : Contraction K) (s : ℝ) : Contraction (curve K s) :=
  h.adjusted (exp_pos _)

variable (P : Frame E)

theorem error_deriv (h : Contraction K) (s : ℝ) :
    HasDerivAt (fun u => P.f (curve K u)) (2 * P.Q (curve K s)) s := by
  have h₁ := (h.curve_deriv s).clm_apply (hasDerivAt_const s P.e)
  have h₂ := ((hasDerivAt_const s P.e).inner ℝ h₁).const_sub 1
  convert h₂ using 1
  simp only [Frame.Q, Frame.x, map_zero, add_zero, inner_zero_left,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply, real_inner_smul_right, inner_sub_right,
    ← (h.curve_contra s).symm,neg_mul,neg_neg]

theorem error_nonneg (h : Contraction K) (s : ℝ) : 0 ≤ P.f (curve K s) :=
  sub_nonneg.mpr (((h.curve_contra s).upper P.e).trans_eq P.dot)

theorem Q_le_error (h : Contraction K) (s : ℝ) :
    P.Q (curve K s) ≤ P.f (curve K s) :=
  (P.Q_bounds (h.curve_contra s)).2.trans (mul_le_of_le_one_left (h.error_nonneg P s)
    (((h.curve_contra s).upper P.e).trans_eq P.dot))

theorem error_mono (h : Contraction K) : Monotone fun u => P.f (curve K u) := by
  apply monotone_of_deriv_nonneg
  · exact fun s => (h.error_deriv P s).differentiableAt
  · intro s
    rw [(h.error_deriv P s).deriv]
    exact mul_nonneg (by norm_num) (P.Q_bounds (h.curve_contra s)).1

theorem error_bound (h : Contraction K) (s : ℝ) :
    P.f (curve K s) ≤ exp (2 * max s 0) * P.f K := by
  let F := fun u => exp (-2*u) * P.f (curve K u)
  have d (t : ℝ) : HasDerivAt F (exp (-2*t) * (2 * P.Q (curve K t)) +
      exp (-2*t) * (-2) * P.f (curve K t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-2)).exp).mul (h.error_deriv P t) using 1
    ring
  have hd : Antitone F := by
    apply antitone_of_deriv_nonpos
    · exact fun u => (d u).differentiableAt
    · intro t
      rw [(d t).deriv]
      linarith only [mul_le_mul_of_nonneg_left (h.Q_le_error P t) (exp_pos (-2*t)).le]
  have H := hd (le_max_right s 0)
  simp only [F, mul_zero,exp_zero,one_mul,curve_zero] at H
  apply (h.error_mono P (le_max_left s 0)).trans
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at H
  exact H

end Contraction

end EntropySecondOrder
