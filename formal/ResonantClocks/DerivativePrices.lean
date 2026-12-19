import ResonantClocks.TypicalPrices

/-! The last assertion of the counting lemma. Given the two dimension
formulas from the resonant-clock paper, the generic value of the
linear-image dimension of the differential equals the image dimension. -/
noncomputable section
namespace ResonantClocks.LabelTests
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open scoped ENNReal

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))


open PadicOverlap Module ResonantClocks.Sublevel ResonantClocks.LabelPrice

theorem attains_unique {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {H : Set (Y →ₗ[ℝ] Y)} {f : Submodule ℝ Y → ℝ} {a b : ℝ}
    (ha : attains H f a) (hb : attains H f b) : a = b := by
  obtain ⟨⟨U,hU,h⟩,h1⟩ := ha
  obtain ⟨⟨V,hV,g⟩,h2⟩ := hb
  exact le_antisymm ((h1 V hV).trans_eq g) ((h2 U hU).trans_eq h)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {J : Type*} [Fintype J] {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]

theorem derivative_price (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω)
    (G : (∀ i, E i) → Z) (hG : AnalyticOnNhd ℝ G Ω)
    (H : Set ((∀ i, E i) →ₗ[ℝ] (∀ i, E i)))
    (B : ∀ j n, W j n → X j n → ∀ i, E i) (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {h : Submodule ℝ (∀ i, E i) → ℝ} (hl : HasPrices H B μ time h)
    (d : ((∀ i, E i) →L[ℝ] Z) → ℝ) (s : ℝ)
    (linear : ∀ L : (∀ i, E i) →L[ℝ] Z,
      attains H (fun V => (finrank ℝ (V.map L.toLinearMap) : ℝ) + h V) (d L))
    (image : attains H (fun V => (maximumRank
      (fun a : Ω => (fderiv ℝ G a.val).toLinearMap) V : ℝ) + h V) s) :
    ∀ᵐ x ∂(law D).restrict Ω, d (fderiv ℝ G x) = s := by
  have hx := generic_formula D H B μ time hf ho hΩ (fun x => (fderiv ℝ G x).toLinearMap)
    (fun y x h => dir_analytic (hG x h) y) hl (fun x => d (fderiv ℝ G x)) (fun _ _ => linear _)
  exact hx.mono fun _ h => attains_unique h image

end ResonantClocks.LabelTests
