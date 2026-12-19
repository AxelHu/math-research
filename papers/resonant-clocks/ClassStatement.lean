import ResonantClocks.ProductTestMinimum

/-! Direct-sum forms of the counting lemma in paper 166 and the common
price proposition in paper 164. The linear dimension formulas and existence
of class entropy rates are explicit inputs. -/
noncomputable section
namespace ResonantClocks.Statements
open ResonantClocks.LabelTests
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open scoped ENNReal

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))

open PadicOverlap Module ResonantClocks.Sublevel ResonantClocks.LabelPrice

variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j)) {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → X j n → Y j)
    (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {q h : ∀ j, Submodule ℝ (Y j) → ℝ}

theorem analytic_linear_family (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (L : (∀ i, E i) → (∀ j, Y j) →ₗ[ℝ] Z)
    (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    (hl : ClassRates H B μ time h)
    (d : (∀ i, E i) → ℝ)
    (linear : ∀ x ∈ Ω, classMinimum H h (fun V => finrank ℝ (V.map (L x))) (d x)) :
    ∀ᵐ x ∂(Measure.pi (fun i => (D i).measure)).restrict Ω,
      classMinimum H h (fun V => ⨆ a : Ω, finrank ℝ (V.map (L a.val))) (d x) := by
  have he := class_generic D H B μ time hf ho hΩ.isPreconnected L hL hl d
    (fun x hx => (product_minimum H h (fun V => finrank ℝ (V.map (L x))) _).mpr (linear x hx))
  exact he.mono fun x hx =>
    (product_minimum H h (maximumRank (fun a : Ω => L a.val)) (d x)).mp hx

theorem common (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (G : (∀ i, E i) → Z) (hG : AnalyticOnNhd ℝ G Ω)
    (e : (∀ j, Y j) ≃ₗ[ℝ] (∀ i, E i))
    (hl : ClassRates H B μ time h) (hq : Nested H q h)
    (d : ((∀ i, E i) →L[ℝ] Z) → ℝ) (s : ℝ)
    (linear : ∀ L : (∀ i, E i) →L[ℝ] Z, classMinimum H q
      (fun V => finrank ℝ (V.map (L.toLinearMap.comp e.toLinearMap))) (d L))
    (minimum : classMinimum H q
      (fun V => ⨆ a : Ω, finrank ℝ (V.map ((fderiv ℝ G a.val).toLinearMap.comp e.toLinearMap))) s) :
    ∀ᵐ x ∂(Measure.pi (fun i => (D i).measure)).restrict Ω, d (fderiv ℝ G x) = s := by
  apply regrouped_derivative D H B μ time hf ho hΩ G hG e hl hq d s
  · intro L
    exact (product_minimum H q (fun V => finrank ℝ (V.map
      (L.toLinearMap.comp e.toLinearMap))) (d L)).mpr (linear L)
  · exact (product_minimum H q (maximumRank (fun a : Ω =>
      (fderiv ℝ G a.val).toLinearMap.comp e.toLinearMap)) s).mpr minimum

#print axioms ResonantClocks.LabelTests.countable_class_prices
#print axioms analytic_linear_family
#print axioms common

end ResonantClocks.Statements
