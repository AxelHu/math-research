import ResonantClocks.AlmostMaximal

/-! Paper 164, lemma labelled "analytic". Restate uniformity without
the library's product abbreviation or any certificate of nonflatness. -/
open MeasureTheory SimilarityDimension ResonantClocks
noncomputable section

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i)) (hf : ∀ i, (D i).Full)
    {Ω : Set (∀ i, E i)} (hΩ : IsConnected Ω)

include hf hΩ

example {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : P →ₗ[ℝ] ((∀ i, E i) → ℝ))
    (hF : ∀ p, AnalyticOnNhd ℝ (F p) Ω)
    (hsep : ∀ p, (∀ x ∈ Ω, F p x = 0) → p = 0)
    {K : Set (∀ i, E i)} (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ p, ‖p‖ = 1 → ∀ u : ℝ, 0 < u → u < 1 →
      (Measure.pi fun i => (D i).measure).real {x ∈ K | |F p x| ≤ u} ≤ C * u ^ α := by
  have hn : ∀ p, p ≠ 0 → ∃ x ∈ Ω, F p x ≠ 0 := by
    intro p hp
    by_contra! hz
    exact hp (hsep p hz)
  obtain ⟨C,α,hC,hα,h⟩ := Sublevel.unit_sphere D hf hΩ.isPreconnected hK hsub F hF hn
  exact ⟨C,α,hC,hα,fun p hp u hu _ => h p hp u hu⟩

example {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (ho : IsOpen Ω) (L : (∀ i, E i) → Y →ₗ[ℝ] Z)
    (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    {S : Set (Submodule ℝ Y)} (hS : S.Countable) :
    ∀ᵐ x ∂(Measure.pi (fun i => (D i).measure)).restrict Ω,
      ∀ V ∈ S, ∀ y ∈ Ω, Module.finrank ℝ (V.map (L y)) ≤ Module.finrank ℝ (V.map (L x)) := by
  rw [ae_restrict_iff' ho.measurableSet]
  filter_upwards [GenericRank.simultaneous D hf ho hΩ.isPreconnected L hL hS] with x hx
  intro h V hV y hy
  rw [hx h V hV]
  exact le_ciSup (LabelPrice.rankFamily_bounded (fun a : Ω => L a.val) V) (⟨y,hy⟩ : Ω)

#print axioms ResonantClocks.Sublevel.unit_sphere
#print axioms ResonantClocks.GenericRank.simultaneous
