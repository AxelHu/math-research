import MovingLinks.SummedGain

/-! Choose one tube exponent before taking a common open
neighborhood. Both error terms then give a power of the same scale. -/
noncomputable section
namespace MovingLinks
open MeasureTheory Metric Set Module Function MovingExceptions.Strips
open scoped ENNReal
variable {E X : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    [MeasurableSpace (X →L[ℝ] Target k)] [BorelSpace (X →L[ℝ] Target k)]

theorem combine {M c α q B : ℝ} (hM : 1 ≤ M) (hα : 2*α = q)
    (G G₀ : ℝ≥0∞) :
    G * ENNReal.ofReal (M^(-c)) + ENNReal.ofReal (M^(α-q)*B)*G₀ ≤
      (G + ENNReal.ofReal B * G₀) * ENNReal.ofReal (M^(-(min c α))) := by
  rw [add_mul, show α-q = -α by linarith, ENNReal.ofReal_mul (Real.rpow_nonneg
    (zero_le_one.trans hM) _)]
  apply add_le_add
  · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg (min_le_left ..)))) _
  · rw [mul_comm (ENNReal.ofReal (M^(-α))),mul_assoc, mul_comm (ENNReal.ofReal (M^(-α))),
      ← mul_assoc]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg (min_le_right ..)))) _

/-- A uniform band estimate stated entirely in the original parameters.
The constants are fixed before choosing the cylinder family, scale,
cell, perturbation centers, or any witnessing directions. -/
def CellEstimate (E I Z : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype Z]
    (d : ℕ) (A B B₀ D L K τ J K' η : ℝ) (ρ : Measure X) (g : Target k → ℂ)
    (O : Set (X →L[ℝ] Target k)) (a : ℝ) (C₁ : ℝ≥0∞) : Prop :=
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (ξ : Measure Ω) [IsFiniteMeasure ξ]
      (μ : Measure E) [IsFiniteMeasure μ] (U : Set Ω) (C : ι → Set Ω)
      (M : ℝ) (cell : Set E) (a₀ : E)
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
      C₁ * ENNReal.ofReal (M^(-a))

set_option maxHeartbeats 1200000 in
theorem power (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (I Z : Type*) [Fintype I] [Fintype Z] (d : ℕ) (hd : 0 < d)
    (A B H h B₀ D L K τ J K' η : ℝ) (hA : 0 ≤ A) (hl : 0 < h)
    (hB : 0 ≤ B₀) (hD : 0 ≤ D) (hL : 0 ≤ L) (ht : 0 < τ) (hη : 0 < η)
    {ρ : Measure X} [IsProbabilityMeasure ρ] {g : Target k → ℂ} (hg : Measurable g)
    (hl1 : (∫⁻ z, ‖g z‖ₑ) < ∞)
    {Dθ : Set (Target k)} (hθ : ∀ θ ∈ Dθ, h ≤ ‖θ‖ ∧ ‖θ‖ ≤ H)
    {S : Set (X →L[ℝ] Target k)}
    (hgain : ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∃ G : ℝ≥0∞, G < ∞ ∧
      ∃ O : Set (X →L[ℝ] Target k), IsOpen O ∧ S ⊆ O ∧
        MatrixGain ρ g Dθ O ((L*B₀+J)*B₀*K') α c G) :
    ∃ a : ℝ, 0 < a ∧ ∃ C₁ : ℝ≥0∞, C₁ < ∞ ∧
    ∃ O : Set (X →L[ℝ] Target k), IsOpen O ∧ S ⊆ O ∧
      CellEstimate E I Z d A B B₀ D L K τ J K' η ρ g O a C₁ := by
  let β := min 1 τ
  have hβ : 0 < β := lt_min one_pos ht
  let α := (η*β/d)/2
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨c,hc,G,hG,O,hO,hS,hbound⟩ := hgain α hα
  obtain ⟨C₀,_,cell⟩ := averaged (E:=E) I Z d hd A B H h B₀ D L K τ β J K'
    hA hl hB hD hL hβ.le (min_le_left ..) ((min_le_right ..).trans_lt (by linarith)) hg hθ hbound
  refine ⟨min c α, lt_min hc hα, G + ENNReal.ofReal C₀ * (∫⁻ z, ‖g z‖ₑ),
    ENNReal.add_lt_top.mpr ⟨hG,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hl1⟩, O,hO,hS,?_⟩
  intro Ω ι _ _ ξ _ μ _ U C M patch a₀ P F Q V u hμ hξ hcyl hp hU hM hcell
    hsupp hsize hflat hF hF' hQ hP hbase htay hv hnear hu hsub
  exact (cell ξ μ U C M η patch a₀ P F Q V u hμ hξ hcyl hp hU hM hcell hsupp hsize hflat
    hF hF' hQ hP hbase htay hv hnear hu hsub).trans
      (combine hM (by unfold α; ring) _ _)

#print axioms power
end MovingLinks
