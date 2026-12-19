import ProductFibres.FrameLaw

noncomputable section
namespace ProductFibres.IndependentFrame
open MeasureTheory Filter Topology Metric
open scoped ENNReal

/-- Invertible limits in the operator norm. Each word may be chosen
independently on its own alphabet. The two projection facts used from
the source theory are stated in full. -/
theorem all_frames {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, CompleteSpace (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ∀ i, J i → ℝ≥0∞) (hp : ∀ i a, 0 < p i a)
    (A : ∀ i, J i → X i ≃L[ℝ] X i) (b : ∀ i, J i → X i)
    (hs : ∀ i, μ i = ∑ a, p i a • (μ i).map (fun z => b i a + A i a z))
    (D : ((∀ i, X i) →L[ℝ] Y) → ℝ)
    (hex : ∀ P : (∀ i, X i) →L[ℝ] Y, ∀ᵐ z ∂((Measure.pi μ).map P),
      Tendsto (fun r => Real.log (((Measure.pi μ).map P).real (ball z r)) / Real.log r)
        (𝓝[>] 0) (𝓝 (D P))) (hl : LowerSemicontinuous D)
    (g : ((∀ i, X i) ≃L[ℝ] (∀ i, X i)))
    (hg : g.toContinuousLinearMap ∈ closure (Units.val ''
      (Subgroup.closure {h : ((∀ i, X i) →L[ℝ] (∀ i, X i))ˣ |
        (∃ w : ∀ i, List (J i),
          h = (ContinuousLinearEquiv.piCongrRight fun i => Blocks.word A i (w i)).toUnit) ∨
        (∃ r hr, h = Blocks.dilation _ r hr)} : Set _))) :
    ∀ P : (∀ i, X i) →L[ℝ] Y, D (P.comp g.toContinuousLinearMap) = D P :=
  Blocks.frame_dimension μ p hp A b hs D hex hl g.toUnit hg

#print axioms all_frames

end ProductFibres.IndependentFrame
