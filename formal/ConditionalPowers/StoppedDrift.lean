import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Set
namespace ConditionalPowers.StoppedDrift
variable {F V W X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace X]

def variation (U : W→L[ℝ](F→L[ℝ]V)) (B : W→L[ℝ](V→L[ℝ]V)) (M : ℝ) (x:F) (z:V) : W→L[ℝ] V :=
  M⁻¹ • (U.flip x+B.flip z)

set_option backward.isDefEq.respectTransparency false in
theorem data (U : W→L[ℝ](F→L[ℝ]V)) (B : W→L[ℝ](V→L[ℝ]V)) (M : ℝ) (hM : 0<M)
    (v : X→F) (hv : Measurable v) (z : V) (R D : ℝ) (hR : ∀ x,‖v x‖≤R) (hD : ‖z‖≤D) :
    let G := fun x=>variation U B M (v x) z
    (∀ x u,G x u=M⁻¹ • U u (v x)+M⁻¹ • B u z) ∧
    Measurable (fun q : W×X=>G q.2 q.1) ∧
    (∀ ζ,Measurable (fun x=>(G x).adjoint ζ)) ∧
    (∀ x,‖G x‖≤(‖U‖*R+‖B‖*D)/M) ∧
    (∀ ζ x,‖(G x).adjoint ζ‖≤((‖U‖*R+‖B‖*D)/M)*‖ζ‖) := by
  intro G
  let Vary := fun y : F=>variation U B M y z
  have hC : Continuous Vary := continuous_const.smul (U.flip.continuous.add continuous_const)
  have hnorm (x : X) : ‖G x‖≤(‖U‖*R+‖B‖*D)/M := by
    change ‖M⁻¹ • (U.flip (v x)+B.flip z)‖≤_
    apply (norm_smul_le (M⁻¹) (U.flip (v x)+B.flip z)).trans
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hM.le),div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
    have h1 := U.flip.le_opNorm (v x)
    have h2 := B.flip.le_opNorm z
    rw [ContinuousLinearMap.opNorm_flip] at h1 h2
    exact (norm_add_le _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left (hR x) U.opNorm_nonneg))
      (h2.trans (mul_le_mul_of_nonneg_left hD B.opNorm_nonneg)))
  have hf (x : X) (u : W) : G x u=M⁻¹ • U u (v x)+M⁻¹ • B u z := by
    change M⁻¹ • (U u (v x)+B u z)=_
    exact smul_add _ _ _
  refine ⟨hf,?_,?_,hnorm,?_⟩
  · simp only [hf]
    have H : Continuous (fun q : W×F=>M⁻¹ • U q.1 q.2+M⁻¹ • B q.1 z) :=
      (continuous_const.smul ((U.continuous.comp continuous_fst).clm_apply continuous_snd)).add
        (continuous_const.smul ((B.continuous.comp continuous_fst).clm_apply continuous_const))
    exact H.measurable.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  · intro ζ
    have H : Continuous (fun y:F=>(Vary y).adjoint ζ) :=
      ((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=W) (F:=V)).continuous.comp hC).clm_apply continuous_const
    exact H.measurable.comp hv
  · intro ζ x
    exact ((G x).adjoint.le_opNorm ζ).trans (mul_le_mul_of_nonneg_right
      (((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=W) (F:=V)).norm_map (G x)).le.trans (hnorm x)) (norm_nonneg _))

#print axioms data
end ConditionalPowers.StoppedDrift
