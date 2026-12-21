import MovingLinks.ParameterCell

/-! Weighted band decay on one real parameter cell. Bad directions
may change across all stopped cylinders. -/
noncomputable section
namespace MovingLinks
open MeasureTheory Metric Set Module Function MovingExceptions.Strips
open scoped ENNReal
variable {E X : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    [MeasurableSpace (X →L[ℝ] Target k)] [BorelSpace (X →L[ℝ] Target k)]

set_option maxHeartbeats 1000000 in
/-- For the stated compact collection of centers the matrix gain and
the small exceptional mass suffice for the full averaged band. -/
theorem averaged (I Z : Type*) [Fintype I] [Fintype Z] (d : ℕ) (hd : 0 < d)
    (A B H h B₀ D L K τ β J K' : ℝ) (hA : 0 ≤ A) (hl : 0 < h)
    (hB : 0 ≤ B₀) (hD : 0 ≤ D) (hL : 0 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (htau : β < 2*τ)
    {ρ : Measure X} [IsProbabilityMeasure ρ] {g : Target k → ℂ} (hg : Measurable g)
    {Dθ : Set (Target k)} (hθ : ∀ θ ∈ Dθ, h ≤ ‖θ‖ ∧ ‖θ‖ ≤ H)
    {O : Set (X →L[ℝ] Target k)} {α c : ℝ} {G : ℝ≥0∞}
    (hgain : MatrixGain ρ g Dθ O ((L*B₀+J)*B₀*K') α c G) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (ξ : Measure Ω) [IsFiniteMeasure ξ]
      (μ : Measure E) [IsFiniteMeasure μ] (U : Set Ω) (C : ι → Set Ω)
      (M η : ℝ) (cell : Set E) (a₀ : E)
      (P : ι → E → X →L[ℝ] Target k) (F : ι → X ≃L[ℝ] X)
      (Q : ι → E →L[ℝ] X →L[ℝ] Target k)
      (V : Ω → Z → E →L[ℝ] Target k)
      (u : Submodule ℝ E → I → E),
    μ univ ≤ 1 → ξ.real Set.univ ≤ 1 →
    (∀ i, MeasurableSet (C i)) → Pairwise (Disjoint on C) → (∀ i, C i ⊆ U) →
    1 ≤ M → MeasurableSet cell → (∀ᵐ a ∂μ, a ∈ cell) →
    (∀ a ∈ cell, ‖a - a₀‖ ≤ B₀*M⁻¹) → Flat μ d (M^2)⁻¹ (M^(-η)) →
    (∀ i, ‖(F i).symm.toContinuousLinearMap‖ ≤ K) →
    (∀ i, ‖(F i).toContinuousLinearMap‖ ≤ K') →
    (∀ i, ‖Q i‖ ≤ J) → (∀ i, Measurable (P i)) →
    (∀ i, base (P i) a₀ (F i) ∈ O) →
    (∀ i, ∀ a ∈ cell, ‖P i a - P i a₀ - Q i (a-a₀)‖ ≤ L*‖a-a₀‖^2) →
    (∀ x ∈ U, ∀ z, ‖V x z‖ ≤ B) →
    (∀ i, ∀ x ∈ C i, ∀ z, ∃ v, P i a₀ v = 0 ∧ ‖v‖ ≤ 1 ∧ ‖V x z - (Q i).flip v‖ ≤ D*M⁻¹) →
    (∀ J i, u J i ∈ J ∧ ‖u J i‖ ≤ 1) →
    (∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      Sublevel ξ U (fun x => minors (columns (fun z => coords (V x z)) (u J))) A τ) →
    ∑ i, ξ (C i) * (∫⁻ a, band ρ g M (base (P i) a (F i)) ∂μ) ≤
      G * ENNReal.ofReal (M^(-c)) +
        ENNReal.ofReal (M^(α-η*β/d)*C₀) * (∫⁻ z, ‖g z‖ₑ) := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  obtain ⟨C₀,h₀,weighted⟩ := with_tubes (E:=E) (X:=X) (W:=X) (k:=k)
    I Z d hd A B H h B₀ D L K τ β hA hl hD hL hβ hβ' htau
  refine ⟨C₀,h₀,?_⟩
  intro Ω ι _ _ ξ _ μ _ U C M η cell a₀ P F Q V u hμ hξ hc hp hU hM hcell
    hsupp hsize hflat hF hF' hQ hP hO htay hv hnear hu hsub
  letI : ∀ i, CompleteSpace (base (P i) a₀ (F i)).ker :=
    fun i => (base (P i) a₀ (F i)).isClosed_ker.isComplete.completeSpace_coe
  have hμ' : μ.real Set.univ ≤ 1 := by
    simpa only [Measure.real, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hμ
  have hm : 0 < M := zero_lt_one.trans_le hM
  exact weighted ξ μ U C M α η cell a₀ P F (fun i => intoKernel (base (P i) a₀ (F i)))
    Q V u Dθ (fun i => ∫⁻ a, band ρ g M (base (P i) a (F i)) ∂μ)
    (∫⁻ z, ‖g z‖ₑ) (G * ENNReal.ofReal (M^(-c)))
    hμ' hξ hc hp hU hm hcell hsupp hsize hflat hF (fun _ _ => rfl) hθ
    (fun i => perturb_measurable (hP i) _ _ _)
    (fun i => unconditional ρ hg M hm μ hμ (fun a => base (P i) a (F i)))
    (fun i => one_cell hg hB hL hgain hM hμ hsupp hsize (hP i) (hF' i) (hQ i)
      (htay i) (hO i)) htay hv hnear hu hsub

#print axioms averaged
end MovingLinks
