import ConditionalPowers.OriginalStarParamTube
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
namespace ConditionalPowers.OriginalPinMatrixNorm
variable {U X Y:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Cancellation of the stopped pin scale in the matrix norm. The
bound involves only fixed data from the original derivative patch. -/
theorem bound (P:U→X→L[ℝ]Y) (dP:U→U→L[ℝ](X→L[ℝ]Y)) (a v:U) (C:X→L[ℝ]X)
    (M R D K:ℝ) (hM:1≤M) (hR:0<R) (hK:0≤K) (va:‖v‖<R) (at':‖dP a‖≤D)
    (diff:∀ x∈ball a (M⁻¹*R),HasFDerivAt P (dP x) x)
    (lip:∀ x∈ball a (M⁻¹*R),‖dP x-dP a‖≤K*‖x-a‖):
    ‖M • ((P (a+M⁻¹ • v)-P a).comp C)‖≤(D+K*R)*R*‖C‖:=by
  let r:=M⁻¹*R
  have hm:0<M:=zero_lt_one.trans_le hM
  have ir:0<M⁻¹:=inv_pos.mpr hm
  have small:r≤R:=by dsimp [r];exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM) hR.le).trans_eq (one_mul _)
  have hr:0<r:=mul_pos ir hR
  let x:=a+M⁻¹ • v
  have gap:‖x-a‖=M⁻¹*‖v‖:=by dsimp only [x];rw [add_sub_cancel_left,norm_smul_of_nonneg ir.le]
  have hx:x∈ball a r:=by rw [mem_ball,dist_eq_norm,gap];exact mul_lt_mul_of_pos_left va ir
  have bd z (hz:z∈ball a r):‖dP z‖≤D+K*R:=by
    have rad:‖z-a‖≤R:=((show ‖z-a‖<r by simpa only [mem_ball,dist_eq_norm] using hz).le.trans small)
    have tr:=norm_add_le (dP z-dP a) (dP a)
    rw [sub_add_cancel] at tr
    linarith [((lip z hz).trans (mul_le_mul_of_nonneg_left rad hK))]
  have dif:=Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz=>(diff z hz).hasFDerivWithinAt) bd (convex_ball a r) (mem_ball_self hr) hx
  apply (ContinuousLinearMap.opNorm_smul_le M ((P x-P a).comp C)).trans
  rw [Real.norm_of_nonneg hm.le]
  have D0:0≤D+K*R:=add_nonneg ((ContinuousLinearMap.opNorm_nonneg (dP a)).trans at') (mul_nonneg hK hR.le)
  rw [gap] at dif
  calc
    _≤M*( (D+K*R)*(M⁻¹*‖v‖)*‖C‖):=mul_le_mul_of_nonneg_left (((P x-P a).opNorm_comp_le C).trans (mul_le_mul_of_nonneg_right dif (norm_nonneg _))) hm.le
    _=(D+K*R)*‖v‖*‖C‖:=by field_simp
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left va.le D0) (norm_nonneg _)
#print axioms bound
end ConditionalPowers.OriginalPinMatrixNorm
