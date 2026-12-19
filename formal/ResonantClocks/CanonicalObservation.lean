import ResonantClocks.TypicalKernel

/-! The same least minimizer controls all extra observations. The almost
sure quantifier precedes the quantifier over extra maps. This permits
choosing those maps after observing the base point. -/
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

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {J : Type*} [Fintype J] {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → X j n → Y) (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)

theorem canonical_observation (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω) (hm : law D Ω ≠ 0)
    (P : (∀ i, E i) → Y →ₗ[ℝ] Z)
    (hP : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω)
    {h : Submodule ℝ Y → ℝ} (hl : HasPrices H B μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n)
    (d : (∀ i, E i) → ℝ) (ha : ∀ x ∈ Ω, attains H (value (P x) h) (d x)) :
    ∃ (U : Submodule ℝ Y) (s : ℝ), attains H (genericValue Ω P h) s ∧
      leastKernel H (genericValue Ω P h) s U ∧ (∀ x ∈ Ω, d x ≤ s) ∧
      ∀ᵐ x ∂(law D).restrict Ω, d x = s ∧ leastKernel H (value (P x) h) (d x) U ∧
        ∀ (L : Y →ₗ[ℝ] T) (e : ℝ), attains H (value ((P x).prod L) h) e →
          (e = s ↔ U ⊓ (P x).ker ≤ L.ker) := by
  obtain ⟨S,hs,hS,hr⟩ := countable_prices H B μ time hl
  have hsub := price_submodular H B μ time hl ht
  obtain ⟨U,_,s,hb,hc,hub,he⟩ := typical_kernel D H hf ho hΩ hm P hP hs hS hr hsub d ha
  refine ⟨U,s,hb,hc,hub,?_⟩
  filter_upwards [he,ae_restrict_mem ho.measurableSet] with x hx hmem
  refine ⟨hx.1,hx.2,?_⟩
  intro L e hg
  rw [← hx.1]
  exact joint_price (P x) L (ha x hmem) hg hx.2

theorem canonical_strict (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω) (hm : law D Ω ≠ 0)
    (P : (∀ i, E i) → Y →ₗ[ℝ] Z)
    (hP : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω)
    {h : Submodule ℝ Y → ℝ} (hl : HasPrices H B μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n)
    (d : (∀ i, E i) → ℝ) (ha : ∀ x ∈ Ω, attains H (value (P x) h) (d x))
    (e : (∀ i, E i) → (Y →ₗ[ℝ] ℝ) → ℝ)
    (hb : ∀ x ∈ Ω, ∀ L, attains H (value ((P x).prod L) h) (e x L)) :
    ∃ (U : Submodule ℝ Y) (s : ℝ), leastKernel H (genericValue Ω P h) s U ∧
      ∀ᵐ x ∂(law D).restrict Ω, d x = s ∧
        ((∀ L : Y →ₗ[ℝ] ℝ, ¬ (P x).ker ≤ L.ker → s < e x L) ↔ (P x).ker ≤ U) := by
  obtain ⟨U,s,_,hc,_,he⟩ := canonical_observation (T := ℝ) D H B μ time hf ho hΩ hm P hP hl ht d ha
  refine ⟨U,s,hc,?_⟩
  filter_upwards [he,ae_restrict_mem ho.measurableSet] with x hx hmem
  refine ⟨hx.1,?_⟩
  rw [← hx.1]
  exact strict_iff (P x) (e x) (ha x hmem) (hb x hmem) hx.2.1

end ResonantClocks.LabelTests
