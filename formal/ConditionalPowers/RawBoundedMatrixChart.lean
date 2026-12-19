import ConditionalPowers.ParameterChartCutoff
import ConditionalPowers.TorusChart
import Mathlib.Logic.Denumerable
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace ConditionalPowers.RawBoundedMatrixChart
open TorusChart
abbrev Param (X:Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]:=EuclideanSpace ℝ (Fin (Module.finrank ℝ X))
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
/-- Encode all raw bounded matrices in a *single* rescaled Euclidean
chart determined by their common norm bound. Neither the encoded law
nor any tube or integral is renormalized. -/
theorem chart (R:ℝ) (hR:0≤R) : ∃ e:X≃ᵐParam X,∃ U:Param X→L[ℝ]X,
    (∀ x,U (e x)=x) ∧ ∀ x,‖x‖≤R → ‖e x‖≤1/4 := by
  let L:X≃L[ℝ]Param X:=Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq finrank_euclideanSpace_fin.symm)
  obtain ⟨a,ha,H⟩:=ParameterChartCutoff.rescale (W:=Param X) (‖L.toContinuousLinearMap‖*R) (mul_nonneg (norm_nonneg _) hR)
  let e: X≃ᵐParam X := (L.toHomeomorph.trans (Homeomorph.smulOfNeZero a ha.ne')).toMeasurableEquiv
  let U:Param X→L[ℝ]X:=a⁻¹ • L.symm.toContinuousLinearMap
  refine ⟨e,U,?_,?_⟩
  · intro x;change a⁻¹ • L.symm (a • L x)=x
    rw [map_smul,L.symm_apply_apply,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  · intro x hx
    exact (H (L x) ((L.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))).1

omit [FiniteDimensional ℝ X] in
theorem transported (μ:Measure X) (e:X≃ᵐParam X) (U:Param X→L[ℝ]X) (inv:∀ x,U (e x)=x) :
    (μ.map e).map U=μ ∧ ∀ f:X→ℝ≥0∞,(∫⁻ u,f (U u) ∂μ.map e)=∫⁻ x,f x ∂μ := by
  refine ⟨?_,?_⟩
  · rw [Measure.map_map U.continuous.measurable e.measurable]
    have H:(U ∘ e)=id:=funext inv
    rw [H,Measure.map_id]
  · intro f;rw [lintegral_map_equiv];simp only [inv]

theorem tools_for_chart {b:ℕ} (hb:0<b) :
    let W:=EuclideanSpace ℝ (Fin b)
    ∃ basis:OrthonormalBasis (Fin b) ℝ W,DiscreteTopology (lattice basis) ∧ Countable (lattice basis) ∧
      Nonempty (ℕ ≃ (Fin b→ℤ)) := by
  classical
  intro W
  let ob:OrthonormalBasis (Fin b) ℝ W:=EuclideanSpace.basisFun (Fin b) ℝ
  letI : Nonempty (Fin b):=⟨⟨0,hb⟩⟩
  have hd:DiscreteTopology (lattice ob):=by unfold lattice;infer_instance
  have hc:Countable (lattice ob):=by unfold lattice;infer_instance
  exact ⟨ob,hd,hc,inferInstance⟩
#print axioms chart
#print axioms transported
#print axioms tools_for_chart
end ConditionalPowers.RawBoundedMatrixChart
