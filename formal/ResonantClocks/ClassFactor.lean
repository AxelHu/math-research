import ResonantClocks.ClassClosure
import ResonantClocks.FactorCriterion

/-! A single quotient for all additional analytic observations. The
intermediate analytic function exists on an ambient neighbourhood of
each regular value under consideration, independently at each point.
The fibres need not be connected globally. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module PadicOverlap Filter Topology ResonantClocks.Factor
variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j)) {W A : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → A j n → Y j)
    (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {q h : ∀ j, Submodule ℝ (Y j) → ℝ}
    {Ω : Set X} (e : (∀ j, Y j) ≃ₗ[ℝ] X) (G : X → Z)

theorem class_factor (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hg : AnalyticOnNhd ℝ G Ω)
    (hl : ClassRates H B μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n) (hq : Nested H q h)
    {d : ℝ} (ha : classMinimum H q (peakRank Ω (differential e G)) d) :
    ∃ U, invariant H U ∧
      (peakRank Ω (differential e G) (Submodule.pi Set.univ U) : ℝ) +
        (∑ j, q j (U j)) = d ∧
      (∀ V, invariant H V →
        (peakRank Ω (differential e G) (Submodule.pi Set.univ V) : ℝ) +
          (∑ j, q j (V j)) = d → Submodule.pi Set.univ U ≤ Submodule.pi Set.univ V) ∧
      ∀ L : X →L[ℝ] X, L.ker = (Submodule.pi Set.univ U).map e.toLinearMap →
      ∀ F : X → T, AnalyticOnNhd ℝ F Ω → ∀ b : ℝ,
        classMinimum H q (peakRank Ω (differential e fun x => (G x,F x))) b →
        (b = d ↔ ∀ x ∈ Ω,
          finrank ℝ ((Submodule.pi Set.univ U).map (differential e G x)) =
            peakRank Ω (differential e G) (Submodule.pi Set.univ U) →
          Factors (fun y => (G y,L y)) F x) ∧
        (b = d ↔ ∃ x ∈ Ω, Factors (fun y => (G y,L y)) F x) := by
  have hs := submodular_class_quotient H B μ time hl ht hq
  have hmin := (product_minimum H _ _ _).mpr ha
  obtain ⟨W,hw,hfree⟩ := free_observations (T := T) e G ho hΩ hg hs hmin
  obtain ⟨U,hu,rfl⟩ := (stable_iff H _).mp hw.1
  refine ⟨U,hu,?_,?_,?_⟩
  · simpa only [genericValue,peakRank,sumPrice,factor_pi] using hw.2.1
  · intro V hv he
    apply hw.2.2 _ (pi_stable H hv)
    simpa only [genericValue,peakRank,sumPrice,factor_pi] using he
  intro L hl' F hf b hb
  let V := Submodule.pi Set.univ U
  obtain ⟨hreg,hpatch⟩ := hfree F hf b ((product_minimum H _ _ _).mpr hb)
  have hall (he : b = d) := every_regular e G F V L ho hg hf hl' (hreg.mp he)
  have hany (he : ∃ x ∈ Ω, Factors (fun y => (G y,L y)) F x) : b = d := by
    obtain ⟨x,hx,hb'⟩ := he
    exact hpatch.mpr (patch_of_factor e G F V L ho hg hl' x hx hb')
  obtain ⟨R,hr,_,⟨x,hx⟩,hm⟩ := regular_patch hΩ.isPreconnected _
    (differential_analytic e G hg) V (Set.Subset.refl Ω) ho hΩ.nonempty
  exact ⟨⟨hall,fun h => hany ⟨x,hr hx,h x (hr hx) (hm x hx)⟩⟩,
    ⟨fun h => ⟨x,hr hx,hall h x (hr hx) (hm x hx)⟩,hany⟩⟩

/-- Choose the invariant subspaces and one linear realization of the
quotient before the target dimension or the analytic observation. -/
theorem universal_factor (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hg : AnalyticOnNhd ℝ G Ω)
    (hl : ClassRates H B μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n) (hq : Nested H q h)
    {d : ℝ} (ha : classMinimum H q (peakRank Ω (differential e G)) d) :
    ∃ U, invariant H U ∧
      (peakRank Ω (differential e G) (Submodule.pi Set.univ U) : ℝ) +
        (∑ j, q j (U j)) = d ∧
      (∀ V, invariant H V →
        (peakRank Ω (differential e G) (Submodule.pi Set.univ V) : ℝ) +
          (∑ j, q j (V j)) = d → Submodule.pi Set.univ U ≤ Submodule.pi Set.univ V) ∧
      ∃ L : X →L[ℝ] X, L.ker = (Submodule.pi Set.univ U).map e.toLinearMap ∧
      ∀ (n : ℕ) (F : X → Fin n → ℝ), AnalyticOnNhd ℝ F Ω → ∀ b : ℝ,
        classMinimum H q (peakRank Ω (differential e fun x => (G x,F x))) b →
        (b = d ↔ ∀ x ∈ Ω,
          finrank ℝ ((Submodule.pi Set.univ U).map (differential e G x)) =
            peakRank Ω (differential e G) (Submodule.pi Set.univ U) →
          Factors (fun y => (G y,L y)) F x) ∧
        (b = d ↔ ∃ x ∈ Ω, Factors (fun y => (G y,L y)) F x) := by
  obtain ⟨U,hu,hd,hmin,_⟩ := class_factor (T := ℝ) H B μ time e G ho hΩ hg hl ht hq ha
  obtain ⟨L,hl'⟩ := realize_quotient ((Submodule.pi Set.univ U).map e.toLinearMap)
  refine ⟨U,hu,hd,hmin,L,hl',?_⟩
  intro n F hf b hb
  obtain ⟨V,hv,he,hmin',hf'⟩ :=
    class_factor (T := Fin n → ℝ) H B μ time e G ho hΩ hg hl ht hq ha
  have heq : Submodule.pi Set.univ V = Submodule.pi Set.univ U :=
    le_antisymm (hmin' U hu hd) (hmin V hv he)
  rw [heq] at hf'
  exact hf' L hl' F hf b hb

end ResonantClocks.LabelTests
