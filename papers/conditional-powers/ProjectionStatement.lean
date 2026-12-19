import ConditionalPowers.ProjectionInputs

/-! Standalone formulation of both projection inputs, including the
quantifier order of clipping and lower grid entropy. -/
noncomputable section
namespace ConditionalPowers.ProjectionStatement
open MeasureTheory Real Set Filter Topology Metric
open TransferStops BernoulliPrepend RealStopGeometry NormalizedWordOperator
  EntropyFromLabels MeasureLabelEntropy BlockGridGeometry

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
    {J : Type*} [Fintype J] [DecidableEq J]

theorem uniform_projection
    (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i z, code i z = b i (z 0) + L i (z 0) (code i (fun j => z (j+1))))
    (d : ∀ i, A i → ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i a, δ ≤ d i a)
    (pad : ∀ i, A i)
    (hL : ∀ i a x, ‖L i a x‖ = exp (-d i a) * ‖x‖)
    {R : ℝ} (hr : ∀ x, ‖eval code x‖ ≤ R)
    (dim : ((∀ i, T i) →L[ℝ] (J → ℝ)) → ℝ) (hl : LowerSemicontinuous dim)
    (hex : ∀ P : (∀ i, T i) →L[ℝ] (J → ℝ),
      let ν := ((addressLaw p).map (eval code)).map P
      ∀ᵐ z ∂ν, Tendsto (fun r => log (ν.real (ball z r)) / log r) (𝓝[>] 0) (𝓝 (dim P))) :
    let ξ := (addressLaw p).map (eval code)
    (∀ P G, G ∈ closure (frames L d pad) → dim (P.comp G) = dim P) ∧
    ∀ S : Set ((∀ i, T i) →L[ℝ] (J → ℝ)), IsCompact S →
      ∀ s : ℝ, 0 ≤ s → (∀ P ∈ S, s < dim P) →
      ∃ t A₀ l₀ : ℝ, s < t ∧ ∀ l : ℝ, 0 < l → l₀ ≤ l → ∃ K : ℕ, ∀ P ∈ S,
        t*l - A₀ ≤ ∑ y, sh (labelProbability ξ (fun x => observe K (exp l • P x)) y) :=
  GridJump.source_inputs p hp L b code hm rec d hδ hd pad hL hr dim hl hex

#print axioms uniform_projection

end ConditionalPowers.ProjectionStatement
