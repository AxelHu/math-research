import ConditionalPowers.RawTransverseChart
import ConditionalPowers.WindowLayer
import ConditionalPowers.FixedKernelFrame
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalRawWindow
open TubeGridLabels WindowCell FixedKernelFrame
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
local instance completeX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance completeK {k:ℕ} (P:X→L[ℝ]E k):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
omit [FiniteDimensional ℝ Y] in
/-- Push one actual window piece onto perturbation matrices. Its bounded
support and subprobability are preserved; its ambient transverse cap
implies the original quantifier over true orthonormal chart coordinates.
There is no renormalization, inversion of the parameter map, or density. -/
theorem push {b k:ℕ} [MeasurableSpace (X→L[ℝ]E k)] [BorelSpace (X→L[ℝ]E k)]
    (P:X→L[ℝ]E k) (hs:Surjective P) (C:E b→L[ℝ](Y→L[ℝ]E k)) (J:X→L[ℝ]Y)
    (M:ℝ) (hM:0<M) (j:Fin b→ℤ) (a:E b) (ha:a∈cell M⁻¹ j)
    (μ:Measure (E b)) (hμ:μ univ≤1) (hcell:μ (cell M⁻¹ j)ᶜ=0) (Ω:Set (E k)) (K:ℝ≥0∞):
    let U:=fun x:E b=>(C (M • (x-a))).comp J
    let σ:=μ.map U
    (∀ θ∈Ω,∀ y:X,μ {x|dist (P.ker.subtypeL (P.ker.orthogonalProjection ((U x).adjoint θ))) y≤M⁻¹}≤K) →
    σ univ≤1 ∧ (∀ᵐ V ∂σ,‖V‖≤‖C‖*((b:ℝ)+1)*‖J‖) ∧
      ∃ T:X→L[ℝ]Coord X (E k),(∀ w,‖T w‖=‖P.ker.orthogonalProjection w‖) ∧
      ∀ θ∈Ω,∀ y,σ.map (fun V=>T (V.adjoint θ)) (closedBall y M⁻¹)≤K := by
  intro U σ ht
  have hU:Continuous U:=(C.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))).clm_comp continuous_const
  refine ⟨?_,?_,?_⟩
  · simpa only [σ,Measure.map_apply hU.measurable MeasurableSet.univ,Set.preimage_univ] using hμ
  · apply (ae_map_iff hU.measurable.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).mpr
    filter_upwards [show ∀ᵐ x ∂μ,x∈cell M⁻¹ j from ae_iff.mpr hcell] with x hx
    have dist':=cell_diameter M⁻¹ (inv_pos.mpr hM) x a (hx.trans ha.symm)
    have bd:‖M • (x-a)‖≤(b:ℝ)+1:=by
      rw [norm_smul_of_nonneg hM.le,←dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left dist' hM.le).trans_eq (by field_simp)
    exact ((C (M • (x-a))).opNorm_comp_le J).trans (mul_le_mul_of_nonneg_right ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left bd (norm_nonneg _))) (norm_nonneg _))
  · obtain ⟨T,_,hT,_⟩:=RawTransverseChart.exists_chart P (FixedKernelFrame.dimension P hs)
    refine ⟨T,hT,?_⟩;intro θ hθ y
    let Q:=P.ker.subtypeL.comp P.ker.orthogonalProjection
    let obs:=fun V:X→L[ℝ]E k=>V.adjoint θ
    have hf:Measurable obs:=(ContinuousLinearMap.adjoint.continuous.clm_apply continuous_const).measurable
    apply OrthogonalChartBalls.same_radius σ obs Q T (Q.continuous.measurable.comp hf) (T.continuous.measurable.comp hf) hT _ _ _ y
    intro y'
    rw [show σ=μ.map U from rfl,Measure.map_map (Q.continuous.measurable.comp hf) hU.measurable,
      Measure.map_apply ((Q.continuous.measurable.comp hf).comp hU.measurable) isClosed_closedBall.measurableSet]
    exact ht θ hθ y'
#print axioms push
end ConditionalPowers.OriginalRawWindow
