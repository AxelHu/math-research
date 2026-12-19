import ResonantClocks.AlmostMaximal
import ResonantClocks.LabelEntropy

/-! Generic exact-label minima (paper 166, Lemma labelled "count").
The sequence of finite laws gives the price function through its actual
Shannon limits. The argument does not require a measurable minimizer. -/
noncomputable section
namespace ResonantClocks.LabelTests
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open PadicOverlap Module ResonantClocks.GenericRank ResonantClocks.Sublevel ResonantClocks.LabelPrice

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))

variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable (H : Set (Y →ₗ[ℝ] Y))

def attains (f : Submodule ℝ Y → ℝ) (d : ℝ) : Prop :=
  (∃ V, Stable H V ∧ f V = d) ∧ ∀ V, Stable H V → d ≤ f V

omit [FiniteDimensional ℝ Y] in
theorem attains_transfer {f g : Submodule ℝ Y → ℝ}
    (hfg : ∀ V, Stable H V → f V ≤ g V)
    (hgf : ∀ V, Stable H V → ∃ U, Stable H U ∧ g U ≤ f V) (d : ℝ) :
    attains H f d ↔ attains H g d := by
  constructor
  · rintro ⟨⟨V,hV,he⟩,hl⟩
    obtain ⟨U,hU,h⟩ := hgf V hV
    refine ⟨⟨U,hU,le_antisymm (h.trans_eq he) ((hl U hU).trans (hfg U hU))⟩,?_⟩
    exact fun T hT => (hl T hT).trans (hfg T hT)
  · rintro ⟨⟨V,hV,he⟩,hl⟩
    have h (T) (hT : Stable H T) : d ≤ f T := by
      obtain ⟨U,hU,hu⟩ := hgf T hT
      exact (hl U hU).trans hu
    exact ⟨⟨V,hV,le_antisymm ((hfg V hV).trans_eq he) (h V hV)⟩,h⟩

theorem typical_minima (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω)
    (L : (∀ i, E i) → Y →ₗ[ℝ] Z) (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    {h : Submodule ℝ Y → ℝ} {S : Set (Submodule ℝ Y)} (hs : S.Countable)
    (hS : ∀ V ∈ S, Stable H V) (hr : ∀ V, Stable H V → ∃ U ∈ S, U ≤ V ∧ h U = h V) :
    ∀ᵐ x ∂law D, x ∈ Ω → ∀ d : ℝ,
      attains H (fun V => (finrank ℝ (V.map (L x)) : ℝ) + h V) d ↔
      attains H (fun V => (maximumRank (fun a : Ω => L a.val) V : ℝ) + h V) d := by
  filter_upwards [simultaneous D hf ho hΩ L hL hs] with x hx
  intro hmem d
  apply attains_transfer
  · intro V _
    have hu := le_ciSup (rankFamily_bounded (fun a : Ω => L a.val) V) (⟨x,hmem⟩ : Ω)
    exact add_le_add_left (Nat.cast_le.mpr hu) _
  · intro V hV
    obtain ⟨U,hU,hu,he⟩ := hr V hV
    refine ⟨U,hS U hU,?_⟩
    rw [he,← hx hmem U hU]
    have hh := Submodule.finrank_mono (Submodule.map_mono (f := L x) hu)
    exact add_le_add_left (Nat.cast_le.mpr hh) _

variable {J : Type*} [Fintype J] {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (A' : ∀ j n, W j n → X j n → Y) (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)

theorem generic_formula (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω)
    (L : (∀ i, E i) → Y →ₗ[ℝ] Z) (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    {h : Submodule ℝ Y → ℝ} (hl : HasPrices H A' μ time h)
    (d : (∀ i, E i) → ℝ)
    (linear : ∀ x ∈ Ω, attains H (fun V => (finrank ℝ (V.map (L x)) : ℝ) + h V) (d x)) :
    ∀ᵐ x ∂(law D).restrict Ω,
      attains H (fun V => (maximumRank (fun a : Ω => L a.val) V : ℝ) + h V) (d x) := by
  obtain ⟨S,hs,hS,hr⟩ := countable_prices H A' μ time hl
  rw [ae_restrict_iff' ho.measurableSet]
  filter_upwards [typical_minima D H hf ho hΩ L hL hs hS hr] with x hx
  exact fun hmem => (hx hmem _).mp (linear x hmem)

end ResonantClocks.LabelTests
