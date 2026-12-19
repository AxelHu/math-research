import ConditionalPowers.OriginalStarScalar
import ConditionalPowers.TaylorSmoothing
import Mathlib.Tactic
noncomputable section
open Set Metric MeasureTheory Real
open scoped ENNReal
namespace ConditionalPowers.OriginalPinRescaling
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- A genuine stopped pin: the unrestricted source only has a slab
bound and bounded support. For the normalized matrix observable the
Taylor error and the lower differential bound are proved, not assumed. -/
theorem tube (μ:Measure X) (hμ:μ univ≤1) (S α:ℝ) (hα:0≤α)
    (slab:∀ (L:X→L[ℝ]ℝ),‖L‖=1 → ∀ c r:ℝ,0<r → r≤1 →
      μ {x| |L x-c|≤r}≤ENNReal.ofReal (S*r^α))
    (M D R β K:ℝ) (hM:0<M) (hD:0<D) (hR:0<R) (hβ:0<β) (hK:0≤K)
    (C:X≃L[ℝ]X) (hinv:‖C.symm.toContinuousLinearMap‖≤D)
    (z₀ a₀:X) (supp:∀ᵐ z ∂μ,‖C (z-z₀)‖<R) (H:X→Y) (dH:X→X→L[ℝ]Y)
    (hd:∀ x∈ball a₀ (M⁻¹*R),HasFDerivAt H (dH x) x)
    (hLip:∀ x∈ball a₀ (M⁻¹*R),‖dH x-dH a₀‖≤K*‖x-a₀‖)
    (hLow:β≤‖dH a₀‖) (y:Y):
    μ {z|dist (M • (H (a₀+M⁻¹ • C (z-z₀))-H a₀)) y≤M⁻¹}≤
      ENNReal.ofReal (((max S 1)*((K*R^2+1)/((β/D)/2))^α)*M^(-α)):=by
  let A:=(dH a₀).comp C.toContinuousLinearMap
  have eq:A.comp C.symm.toContinuousLinearMap=dH a₀:=by ext x;change dH a₀ (C (C.symm x))=dH a₀ x;rw [C.apply_symm_apply]
  have lower:β/D≤‖A‖:=by
    apply (div_le_iff₀ hD).mpr
    calc
      _≤‖dH a₀‖:=hLow
      _=‖A.comp C.symm.toContinuousLinearMap‖:=congrArg norm eq.symm
      _≤‖A‖*‖C.symm.toContinuousLinearMap‖:=A.opNorm_comp_le _
      _≤_:=mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
  apply OriginalStarScalar.tube_ae μ hμ S α hα slab (β/D) (K*R^2) (div_pos hβ hD) (mul_nonneg hK (sq_nonneg _)) A lower M hM z₀ 0 _ _ y
  filter_upwards [supp] with z hz
  let a:=a₀+M⁻¹ • C (z-z₀)
  have r:0<M⁻¹*R:=mul_pos (inv_pos.mpr hM) hR
  have e:a-a₀=M⁻¹ • C (z-z₀):=add_sub_cancel_left ..
  have ha:a∈ball a₀ (M⁻¹*R):=by rw [mem_ball,dist_eq_norm,e,norm_smul_of_nonneg (inv_nonneg.mpr hM.le)];exact mul_lt_mul_of_pos_left hz (inv_pos.mpr hM)
  have hh:=TaylorSmoothing.quadratic_linearization H dH a₀ r hK hd hLip a ha
  have id':M • (H a-(H a₀+dH a₀ (a-a₀)))=M • (H a-H a₀)-A (z-z₀):=by
    rw [←sub_sub,e,map_smul,smul_sub,smul_smul,mul_inv_cancel₀ hM.ne',one_smul];rfl
  change ‖M • (H a-H a₀)-(0+A (z-z₀))‖≤K*R^2*M⁻¹
  rw [zero_add,←id',norm_smul_of_nonneg hM.le]
  exact (mul_le_mul_of_nonneg_left hh hM.le).trans_eq (by field_simp)
#print axioms tube
end ConditionalPowers.OriginalPinRescaling
