import ConditionalPowers.OriginalPinRescaling
import ConditionalPowers.OriginalStarMotion
import Mathlib.Tactic
noncomputable section
open Set Metric Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalStarParamTube
open OriginalStarMotion
variable {X U:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
local instance compX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance compK {s:ℕ} (P:X→L[ℝ]V s):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- The true ambient kernel test of the matrix difference in a stopped
pin cylinder. Taylor control concerns the untested original row map P
as a function of the pin, not the scalar or transverse observable. -/
theorem tube {s:ℕ} (μ:Measure U) (hμ:μ univ≤1) (S α:ℝ) (hα:0≤α)
    (slab:∀ (L:U→L[ℝ]ℝ),‖L‖=1 → ∀ c r:ℝ,0<r → r≤1 →
      μ {z| |L z-c|≤r}≤ENNReal.ofReal (S*r^α))
    (M D R β K B:ℝ) (hM:0<M) (hD:0<D) (hR:0<R) (hβ:0<β) (hK:0≤K)
    (A:U≃L[ℝ]U) (hinv:‖A.symm.toContinuousLinearMap‖≤D)
    (z₀ a₀:U) (supp:∀ᵐ z ∂μ,‖A (z-z₀)‖<R)
    (P:U→X→L[ℝ]V s) (dP:U→U→L[ℝ](X→L[ℝ]V s))
    (hd:∀ a∈ball a₀ (M⁻¹*R),HasFDerivAt P (dP a) a)
    (hLip:∀ a∈ball a₀ (M⁻¹*R),‖dP a-dP a₀‖≤K*‖a-a₀‖)
    (C:X≃L[ℝ]X) (θ:V s) (hb:‖C.toContinuousLinearMap‖*‖θ‖≤B)
    (hs:Surjective (P a₀))
    (low:β≤‖OriginalGrassmannOperator.op (dP a₀) ((P a₀).comp C.toContinuousLinearMap) C.toContinuousLinearMap θ‖)
    (y:X):
    let Q:=(P a₀).comp C.toContinuousLinearMap
    let V':=fun z=>M • ((P (a₀+M⁻¹ • A (z-z₀))-P a₀).comp C.toContinuousLinearMap)
    μ {z|dist (Q.ker.subtypeL (Q.ker.orthogonalProjection ((V' z).adjoint θ))) y≤M⁻¹}≤
      ENNReal.ofReal (((max S 1)*((B*K*R^2+1)/((β/D)/2))^α)*M^(-α)):=by
  intro Q V'
  let T:=(OriginalMovingProjection.formula Q).comp (C.toContinuousLinearMap.adjoint.comp (OriginalGrassmannOperator.eval (Y:=X) θ))
  have sur:Surjective Q:=hs.comp C.surjective
  have val (W:X→L[ℝ]V s):T W=Q.ker.subtypeL (Q.ker.orthogonalProjection ((W.comp C.toContinuousLinearMap).adjoint θ)):=by
    rw [ContinuousLinearMap.adjoint_comp]
    change OriginalMovingProjection.formula Q (C.toContinuousLinearMap.adjoint (W.adjoint θ))=_
    rw [OriginalMovingProjection.eq_projection Q sur];rfl
  have bpos:0≤B:=(mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hb
  have hT:‖T‖≤B:=ContinuousLinearMap.opNorm_le_bound T bpos fun W=>by
    rw [val];change ‖Q.ker.orthogonalProjection ((W.comp C.toContinuousLinearMap).adjoint θ)‖≤_
    calc
      _≤‖(W.comp C.toContinuousLinearMap).adjoint θ‖:=Q.ker.norm_orthogonalProjection_apply_le _
      _≤‖(W.comp C.toContinuousLinearMap).adjoint‖*‖θ‖:=ContinuousLinearMap.le_opNorm _ _
      _=‖W.comp C.toContinuousLinearMap‖*‖θ‖:=by rw [ContinuousLinearMap.adjoint.norm_map]
      _≤(‖W‖*‖C.toContinuousLinearMap‖)*‖θ‖:=mul_le_mul_of_nonneg_right (W.opNorm_comp_le _) (norm_nonneg _)
      _≤B*‖W‖:=by rw [mul_assoc,mul_comm B];exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  let H:=fun a=>T (P a)
  let dH:=fun a=>T.comp (dP a)
  have hder (a:U) (ha:a∈ball a₀ (M⁻¹*R)):HasFDerivAt H (dH a) a:=T.hasFDerivAt.comp a (hd a ha)
  have hLip' (a:U) (ha:a∈ball a₀ (M⁻¹*R)):‖dH a-dH a₀‖≤B*K*‖a-a₀‖:=by
    change ‖T.comp (dP a)-T.comp (dP a₀)‖≤_
    rw [←ContinuousLinearMap.comp_sub,mul_assoc]
    exact (T.opNorm_comp_le _).trans (mul_le_mul hT (hLip a ha) (norm_nonneg _) bpos)
  have hLow:β≤‖dH a₀‖:=low
  have est:=OriginalPinRescaling.tube μ hμ S α hα slab M D R β (B*K) hM hD hR hβ (mul_nonneg bpos hK) A hinv z₀ a₀ supp H dH hder hLip' hLow y
  have eq (z:U):Q.ker.subtypeL (Q.ker.orthogonalProjection ((V' z).adjoint θ))=M • (H (a₀+M⁻¹ • A (z-z₀))-H a₀):=by
    let a:=a₀+M⁻¹ • A (z-z₀)
    have e:V' z=(M • (P a-P a₀)).comp C.toContinuousLinearMap:=by ext x;rfl
    rw [e,←val,map_smul,map_sub]
  simp_rw [eq];exact est
#print axioms tube
end ConditionalPowers.OriginalStarParamTube
