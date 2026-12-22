import EntropySecondOrder.Resolvent
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Differentiating the resolvent in time

The number operator need not commute with the projection matrix.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Contraction

variable [FiniteDimensional ℝ E] {K : E →L[ℝ] E} {r : ℝ}

/-- Matrix inversion along a scalar parameter. -/
theorem inverse_deriv {g : ℝ → E →L[ℝ] E} {v : E →L[ℝ] E} {t : ℝ}
    (hg : HasDerivAt g v t) (h : IsUnit (g t)) :
    HasDerivAt (fun u => Ring.inverse (g u))
      (-(Ring.inverse (g t) * v * Ring.inverse (g t))) t := by
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (Ring.inverse (g t)) (Ring.inverse (g t))) (g t) := by
    obtain ⟨a,ha⟩ := h
    rw [← ha,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) a
  exact hi.comp_hasDerivAt t hg

/-- Derivative at fixed positive parameter r. -/
theorem time_deriv {g : ℝ → E →L[ℝ] E} {v : E →L[ℝ] E} {t : ℝ}
    (hg : HasDerivAt g v t) (h : Contraction (g t)) (hr : 0 < r) :
    HasDerivAt (fun u => adjust (g u) r)
      (r • (resolvent (g t) r * v * resolvent (g t) r)) t := by
  have hd : HasDerivAt (fun u => pencil (g u) r) (-((1-r) • v)) t :=
    by simpa only [zero_sub] using HasDerivAt.sub (hasDerivAt_const t (1 : E →L[ℝ] E))
        (hg.const_smul (1-r))
  have hi := inverse_deriv hd (h.isUnit hr)
  have hm := (hg.mul hi).const_smul r
  have he : resolvent (g t) r =
      1 + (1-r) • (g t * resolvent (g t) r) := by
    ext z
    exact sub_eq_iff_eq_add.mp (h.solve hr z)
  convert hm using 1
  change r • (resolvent (g t) r * v * resolvent (g t) r) =
    r • (v * resolvent (g t) r +
      g t * -(resolvent (g t) r * -((1-r) • v) * resolvent (g t) r))
  conv => lhs; rw [show resolvent (g t) r * v = _ from congrArg (fun a : E →L[ℝ] E => a * v) he]
  simp only [add_mul,one_mul,mul_neg,neg_mul,neg_neg,smul_mul_assoc,
    mul_smul_comm,mul_assoc]

/-- The Riccati inequality is preserved, including all mixed terms. -/
theorem adjust_riccati {P : Frame E} {v : E →L[ℝ] E}
    (h : Contraction K) (hr : 0 < r) (hR : P.Riccati K v) :
    P.Riccati (adjust K r) (r • (resolvent K r * v * resolvent K r)) := by
  intro z
  let u := resolvent K r z
  have hw : ⟪P.D u,K u⟫ - (1-r) * ⟪P.D (K u),K u⟫ = ⟪P.D z,K u⟫ := by
    have H := congrArg (fun w : E => ⟪P.D w,K u⟫) (h.solve hr z)
    simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left] at H
    exact H
  rw [adjust_apply, map_smul,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_left,ContinuousLinearMap.smul_apply,real_inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← h.resolvent_symm hr]
  change -2 * (r * ⟪P.D z,K u⟫) + 2 * (r * (r * ⟪P.D (K u),K u⟫)) ≤ r * ⟪u,v u⟫
  rw [← hw]
  linarith only [mul_le_mul_of_nonneg_left (hR u) hr.le]

end Contraction

end EntropySecondOrder
