import ConditionalPowers.RawTransverseChart
import ConditionalPowers.WindowLayer
import ConditionalPowers.FixedKernelFrame
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalPinMatrixBand
open TubeGridLabels WindowCell FixedKernelFrame
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
local instance completeX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance completeK {k:ℕ} (P:X→L[ℝ]E k):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- A stopped pin word uses its own unnormalised restricted fresh law.
The angular cap may be proved on a larger original pin law, and one
fixed chart is chosen before all angles and all centers. -/
theorem push {A:Type*} [MeasurableSpace A] {k:ℕ} [MeasurableSpace (X→L[ℝ]E k)] [BorelSpace (X→L[ℝ]E k)]
    (P:X→L[ℝ]E k) (hs:Surjective P) (U:A→X→L[ℝ]E k) (mU:Measurable U)
    (μ τ:Measure A) (le:τ≤μ) (hμ:μ univ≤1) (Ω:Set (E k)) (K:ℝ≥0∞) (R r:ℝ) (norm:∀ᵐ a ∂τ,‖U a‖≤R)
    (cap:∀ θ∈Ω,∀ y:X,μ {x|dist (P.ker.subtypeL (P.ker.orthogonalProjection ((U x).adjoint θ))) y≤r}≤K):
    let σ:=τ.map U
    σ univ≤1 ∧ (∀ᵐ V ∂σ,‖V‖≤R) ∧
      ∃ T:X→L[ℝ]Coord X (E k),(∀ w,‖T w‖=‖P.ker.orthogonalProjection w‖) ∧
        ∀ θ∈Ω,∀ y,σ.map (fun V=>T (V.adjoint θ)) (closedBall y r)≤K:=by
  intro σ
  refine ⟨?_,?_,?_⟩
  · rw [show σ=τ.map U from rfl,Measure.map_apply mU MeasurableSet.univ,preimage_univ]
    exact (le univ).trans hμ
  · exact (ae_map_iff mU.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr norm
  · obtain ⟨T,_,hT,_⟩:=RawTransverseChart.exists_chart P (FixedKernelFrame.dimension P hs)
    refine ⟨T,hT,?_⟩;intro θ hθ y
    let Q:=P.ker.subtypeL.comp P.ker.orthogonalProjection
    let obs:=fun V:X→L[ℝ]E k=>V.adjoint θ
    have hf:Measurable obs:=(ContinuousLinearMap.adjoint.continuous.clm_apply continuous_const).measurable
    apply OrthogonalChartBalls.same_radius σ obs Q T (Q.continuous.measurable.comp hf) (T.continuous.measurable.comp hf) hT _ _ _ y
    intro y'
    rw [show σ=τ.map U from rfl,Measure.map_map (Q.continuous.measurable.comp hf) mU,
      Measure.map_apply ((Q.continuous.measurable.comp hf).comp mU) isClosed_closedBall.measurableSet]
    exact (le _).trans (cap θ hθ y')
#print axioms push
end ConditionalPowers.OriginalPinMatrixBand
