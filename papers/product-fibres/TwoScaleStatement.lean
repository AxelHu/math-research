import ProductFibres.ScaleRadius

noncomputable section
namespace ProductFibres.IndependentCap
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

/-- Section 3, with the original ball radii and quantifier order.
The assumptions on S and T come from the dimension and one-scale
inputs in Section 2. The two targets may have different dimensions. -/
theorem at_both_scales {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, FiniteDimensional ℝ (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ∀ i, J i → ℝ≥0∞) (hp : ∀ i a, 0 < p i a)
    (A : ∀ i, J i → X i ≃L[ℝ] X i) (b : ∀ i, J i → X i)
    (hs : ∀ i, μ i = ∑ a, p i a • (μ i).map (fun z => b i a + A i a z))
    (c : ∀ i, J i → ℝ) (hc : ∀ i a, 0 < c i a) (hc' : ∀ i a, c i a < 1)
    (hA : ∀ i a x, ‖A i a x‖ = c i a * ‖x‖)
    (D : ((∀ i, X i) →L[ℝ] Y) → ℝ)
    (hex : ∀ P : (∀ i, X i) →L[ℝ] Y, ∀ᵐ z ∂((Measure.pi μ).map P),
      Tendsto (fun r => Real.log (((Measure.pi μ).map P).real (ball z r)) / Real.log r)
        (𝓝[>] 0) (𝓝 (D P))) (hl : LowerSemicontinuous D) {u v : ℝ}
    (hdel : ∀ S : Set ((∀ i, X i) →L[ℝ] Y), IsCompact S → (∀ P ∈ S, u < D P) →
      ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop, ∀ P ∈ S,
        ∃ ν : Measure (∀ i, X i), ν ≤ Measure.pi μ ∧ 1 - ν.real univ ≤ C * R^(-a) ∧
          ∀ y, ν.real (P ⁻¹' closedBall y R⁻¹) ≤ C * R^(-u))
    {S : Set ((∀ i, X i) →L[ℝ] Y)} (hS : IsCompact S) (hD : ∀ P ∈ S, u < D P)
    {T : Set ((∀ i, X i) →L[ℝ] Z)} (hT : IsCompact T)
    (hQ : ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop, ∀ Q ∈ T,
      ∃ ν : Measure (∀ i, X i), ν ≤ Measure.pi μ ∧ 1 - ν.real univ ≤ C * R^(-a) ∧
        ∀ z, ν.real (Q ⁻¹' closedBall z R⁻¹) ≤ C * R^(-v)) :
    ∃ H C a : ℝ, 0 < H ∧ 0 < C ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
      ∀ P ∈ S, ∀ Q ∈ T, ∃ ξ : Measure (∀ i, X i),
        ξ ≤ Measure.pi μ ∧ 1 - ξ.real univ ≤ H * R^(-a) ∧
        ∀ y z, ξ.real ((P ⁻¹' closedBall y R⁻¹) ∩ (Q ⁻¹' closedBall z (R^(-(1/2:ℝ))))) ≤
          C * R^(-((u+v)/2)) := by
  apply Splice.joint.at_scale
  exact Splice.from_invariant_laws μ p hp A b hs c hc hc' hA D hex hl
    (fun s h₁ h₂ => Splice.powers.uniform (hdel s h₁ h₂)) hS hD hT (Splice.powers.uniform hQ)

#print axioms at_both_scales

end ProductFibres.IndependentCap
