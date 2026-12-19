import ResonantClocks.ClassFactor

/-! A single quotient works in every target dimension. The local
factor is an analytic function on a neighbourhood in the ambient
target, and equality near one point suffices. -/
noncomputable section
namespace ResonantClocks.Statements
open ResonantClocks.LabelTests Module Filter Topology PadicOverlap

variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j)) {W A : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → A j n → Y j)
    (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {q h : ∀ j, Submodule ℝ (Y j) → ℝ}
    {Ω : Set X} (e : (∀ j, Y j) ≃ₗ[ℝ] X) (G : X → Z)

theorem one_quotient_for_all_dimensions (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hg : AnalyticOnNhd ℝ G Ω)
    (hl : ClassRates H B μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n) (hq : Nested H q h)
    {d : ℝ} (ha : classMinimum H q (fun V =>
      ⨆ x : Ω, finrank ℝ (V.map ((fderiv ℝ G x.val).toLinearMap.comp e.toLinearMap))) d) :
    ∃ U : ∀ j, Submodule ℝ (Y j), (∀ j (g : Y j ≃ₗ[ℝ] Y j), g ∈ H j → (U j).map g.toLinearMap = U j) ∧
      ∃ L : X →L[ℝ] X, (∀ v, L (e v) = 0 ↔ ∀ j, v j ∈ U j) ∧
        ∀ (n : ℕ) (F : X → Fin n → ℝ), AnalyticOnNhd ℝ F Ω → ∀ b : ℝ,
          classMinimum H q (fun V => ⨆ x : Ω, finrank ℝ
            (V.map ((fderiv ℝ (fun z => (G z,F z)) x.val).toLinearMap.comp e.toLinearMap))) b →
          (b = d ↔ ∃ x ∈ Ω, ∃ C : Z × X → Fin n → ℝ, AnalyticAt ℝ C (G x,L x) ∧
            ∀ᶠ y in 𝓝 x, F y = C (G y,L y)) := by
  obtain ⟨U,hu,_,_,L,hL,hfree⟩ := universal_factor H B μ time e G ho hΩ hg hl ht hq ha
  refine ⟨U,hu,L,?_,fun n F hf b hb => (hfree n F hf b hb).2⟩
  intro v
  change e v ∈ L.ker ↔ _
  rw [hL]
  constructor
  · rintro ⟨u,hu,he⟩
    have eq : u = v := e.injective he
    subst u
    exact fun j => Submodule.mem_pi.mp hu j (Set.mem_univ _)
  · intro hv
    exact ⟨v,Submodule.mem_pi.mpr fun j _ => hv j,rfl⟩

#print axioms one_quotient_for_all_dimensions
#print axioms ResonantClocks.Factor.of_kernel
#print axioms ResonantClocks.LabelTests.universal_factor
end ResonantClocks.Statements
