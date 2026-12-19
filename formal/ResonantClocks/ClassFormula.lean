import ResonantClocks.ClassQuotients

/-! Product classes in the generic formula and the common-price proposition.
The parameter space is indexed by the original factors. The observed space
is indexed by clock classes and can have unrelated individual dimensions. -/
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

variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j)) {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → X j n → Y j)
    (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {q h : ∀ j, Submodule ℝ (Y j) → ℝ}

theorem class_generic (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω)
    (L : (∀ i, E i) → (∀ j, Y j) →ₗ[ℝ] Z)
    (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    (hl : ClassRates H B μ time h)
    (d : (∀ i, E i) → ℝ)
    (linear : ∀ x ∈ Ω, attains (operators H)
      (fun V => (finrank ℝ (V.map (L x)) : ℝ) + sumPrice h V) (d x)) :
    ∀ᵐ x ∂(law D).restrict Ω, attains (operators H)
      (fun V => (maximumRank (fun a : Ω => L a.val) V : ℝ) + sumPrice h V) (d x) :=
  generic_formula D (operators H) (embedded B) μ time hf ho hΩ L hL
    (class_prices H B μ time h hl) d linear

theorem class_common (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (L : (∀ i, E i) → (∀ j, Y j) →ₗ[ℝ] Z)
    (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    (hl : ClassRates H B μ time h) (hq : Nested H q h)
    (d : (∀ i, E i) → ℝ) (s : ℝ)
    (linear : ∀ x ∈ Ω, attains (operators H)
      (fun V => (finrank ℝ (V.map (L x)) : ℝ) + sumPrice q V) (d x))
    (minimum : attains (operators H)
      (fun V => (maximumRank (fun a : Ω => L a.val) V : ℝ) + sumPrice q V) s) :
    ∀ᵐ x ∂(law D).restrict Ω, d x = s := by
  letI : Nonempty Ω := hΩ.nonempty.to_subtype
  have hn := class_quotients H hq
  have hx := class_generic D H B μ time hf ho hΩ.isPreconnected L hL hl d
    (fun x hx => linear_substitute (L x) hn (linear x hx))
  exact hx.mono fun _ he => attains_unique he (substitute _ hn minimum)

theorem regrouped_derivative (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (G : (∀ i, E i) → Z) (hG : AnalyticOnNhd ℝ G Ω)
    (e : (∀ j, Y j) ≃ₗ[ℝ] (∀ i, E i))
    (hl : ClassRates H B μ time h) (hq : Nested H q h)
    (d : ((∀ i, E i) →L[ℝ] Z) → ℝ) (s : ℝ)
    (linear : ∀ L : (∀ i, E i) →L[ℝ] Z, attains (operators H)
      (fun V => (finrank ℝ (V.map (L.toLinearMap.comp e.toLinearMap)) : ℝ) + sumPrice q V) (d L))
    (minimum : attains (operators H)
      (fun V => (maximumRank (fun a : Ω =>
        (fderiv ℝ G a.val).toLinearMap.comp e.toLinearMap) V : ℝ) + sumPrice q V) s) :
    ∀ᵐ x ∂(law D).restrict Ω, d (fderiv ℝ G x) = s :=
  class_common D H B μ time hf ho hΩ
    (fun x => (fderiv ℝ G x).toLinearMap.comp e.toLinearMap)
    (fun y x hx => dir_analytic (hG x hx) (e y)) hl hq
    (fun x => d (fderiv ℝ G x)) s (fun _ _ => linear _) minimum

end ResonantClocks.LabelTests
