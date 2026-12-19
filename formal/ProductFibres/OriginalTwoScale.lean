import ProductFibres.CompactSupport

/-! Section 3, two-scale cap. The source inputs are the dimension
and one-scale theorems in Section 2. Compact support, the stopped
mixture, and invariance under its normalized frames are consequences. -/
noncomputable section
namespace ProductFibres.Splice
open MeasureTheory Metric Filter Topology Blocks Stop
open ConditionalPowers.FibreMeasure
open scoped ENNReal

variable {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, FiniteDimensional ℝ (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {J : I → Type*} [∀ i, Fintype (J i)]

theorem from_invariant_laws
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ∀ i, J i → ℝ≥0∞) (hp : ∀ i a, 0 < p i a)
    (A : ∀ i, J i → X i ≃L[ℝ] X i) (b : ∀ i, J i → X i)
    (hs : ∀ i, μ i = ∑ a, p i a • (μ i).map (fun z => b i a + A i a z))
    (c : ∀ i, J i → ℝ) (hc : ∀ i a, 0 < c i a) (hc' : ∀ i a, c i a < 1)
    (hA : ∀ i a x, ‖A i a x‖ = c i a * ‖x‖)
    (D : ((∀ i, X i) →L[ℝ] Y) → ℝ)
    (hex : ∀ P : (∀ i, X i) →L[ℝ] Y, exactLocal ((Measure.pi μ).map P) (D P))
    (hl : LowerSemicontinuous D) {u v : ℝ}
    (hdel : ∀ S : Set ((∀ i, X i) →L[ℝ] Y), IsCompact S → (∀ P ∈ S, u < D P) →
      uniform (Measure.pi μ) S u)
    {S : Set ((∀ i, X i) →L[ℝ] Y)} (hS : IsCompact S) (hD : ∀ P ∈ S, u < D P)
    {T : Set ((∀ i, X i) →L[ℝ] Z)} (hT : IsCompact T)
    (hQ : uniform (Measure.pi μ) T v) :
    joint (Measure.pi μ) S T u v := by
  obtain ⟨d,R,hd,hd',hR,hR',hc₀,hc₁⟩ := contractions c hc hc'
  obtain ⟨K,hk,hK⟩ := compact_support μ p A b hs c hA hR hR' hc₁
  let G := (subgroup A : Set (Frame (∀ i, X i)))
  let L := max 1 d⁻¹
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), stopped (Measure.pi μ) G L t := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t ht ht'
    exact crossings μ p A b hs c hA hd hR hc₀ hc₁ hd' hR' ht (le_of_lt ht')
  apply uniform_two hk.isBounded hK (show 0 < L by unfold L; positivity) hw hT hQ
  apply hdel _ (compact_observations hS (compact_bounded G L))
  rintro _ ⟨⟨P,g⟩,⟨hP,hg⟩,rfl⟩
  have hm : g.val ∈ closure (Units.val '' G) :=
    image_closure_subset_closure_image Units.continuous_val ⟨g,hg.2,rfl⟩
  exact (hD P hP).trans_eq (frame_dimension μ p hp A b hs D hex hl g hm P).symm

end ProductFibres.Splice
