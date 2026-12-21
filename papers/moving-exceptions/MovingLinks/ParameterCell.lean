import MovingLinks.MatrixParameters

/-! Apply an open family of matrix estimates directly to the parameter
measure on one small cell, with the same center and the same frame. -/
noncomputable section
namespace MovingLinks
open MeasureTheory Set Metric MovingExceptions.Strips
open scoped ENNReal
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    [MeasurableSpace (X →L[ℝ] Target k)] [BorelSpace (X →L[ℝ] Target k)]

local instance kernelForCell (P : X →L[ℝ] Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  exact P.isClosed_ker.isComplete.completeSpace_coe

def intoKernel (P : X →L[ℝ] Target k) : X →L[ℝ] X :=
  P.ker.subtypeL.comp P.ker.orthogonalProjection

omit [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace X] [BorelSpace X] in
theorem perturb_measurable {P : E → X →L[ℝ] Target k} (hp : Measurable P)
    (a₀ : E) (F : X ≃L[ℝ] X) (M : ℝ) :
    Measurable (perturbation P a₀ F M) := by
  have hc : Continuous (fun D : X →L[ℝ] Target k =>
      M • (D - P a₀).comp F.toContinuousLinearMap) :=
    continuous_const.smul ((continuous_id.sub continuous_const).clm_comp continuous_const)
  exact hc.measurable.comp hp

theorem one_cell {ρ : Measure X} [SFinite ρ] {g : Target k → ℂ} (hg : Measurable g)
    {Ω : Set (Target k)} {O : Set (X →L[ℝ] Target k)} {α c : ℝ} {H : ℝ≥0∞}
    {B L J K : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L)
    (h : MatrixGain ρ g Ω O ((L*B+J)*B*K) α c H)
    {M : ℝ} (hM : 1 ≤ M) {μ : Measure E} [IsFiniteMeasure μ] (hμ : μ univ ≤ 1)
    {cell : Set E} (hs : ∀ᵐ a ∂μ, a ∈ cell) {a₀ : E}
    (hsize : ∀ a ∈ cell, ‖a - a₀‖ ≤ B*M⁻¹)
    {P : E → X →L[ℝ] Target k} (hp : Measurable P)
    {F : X ≃L[ℝ] X} (hF : ‖F.toContinuousLinearMap‖ ≤ K)
    {Q : E →L[ℝ] X →L[ℝ] Target k} (hQ : ‖Q‖ ≤ J)
    (htay : ∀ a ∈ cell, ‖P a - P a₀ - Q (a-a₀)‖ ≤ L*‖a-a₀‖^2)
    (hO : base P a₀ F ∈ O)
    (hcap : ∀ θ ∈ Ω, ∀ y, (μ.map (perturbation P a₀ F M)).map
      (fun V => intoKernel (base P a₀ F) (V.adjoint θ)) (closedBall y M⁻¹) ≤
        ENNReal.ofReal (M^(-α))) :
    (∫⁻ a, band ρ g M (base P a F) ∂μ) ≤ H * ENNReal.ofReal (M^(-c)) := by
  have hu := perturb_measurable hp a₀ F M
  rw [parameter_change ρ hg M (lt_of_lt_of_le zero_lt_one hM) μ P a₀ F hu]
  apply h _ hO M hM _ _ _ hcap
  · rwa [Measure.map_apply hu MeasurableSet.univ, preimage_univ]
  · apply (ae_map_iff hu.aemeasurable
      (measurableSet_le continuous_norm.measurable measurable_const)).mpr
    filter_upwards [hs] with a ha
    exact matrix_norm _ _ _ _ _ hM hb hl (hsize a ha) hQ hF (htay a ha)

#print axioms one_cell
end MovingLinks
