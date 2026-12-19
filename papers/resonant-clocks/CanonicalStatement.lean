import ResonantClocks.ClassClosure
import ResonantClocks.StrictTests

/-! Independent inputs and conclusions for the closure and strictness
criteria. No witnesses for extra observations are needed to choose U. -/
noncomputable section
namespace ResonantClocks.Statements
open ResonantClocks.LabelTests Module Filter Topology PadicOverlap

section Strict

variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]

theorem ignore_full_cost (P : Y →ₗ[ℝ] Z) (S : Set (Submodule ℝ Y))
    (h : Submodule ℝ Y → ℝ) (ht : ⊤ ∈ S) (hz : h ⊤ = 0)
    (d : ℝ) (e : (Y →ₗ[ℝ] ℝ) → ℝ)
    (ha : (∃ V ∈ S, (finrank ℝ (V.map P) : ℝ) + h V = d) ∧
      ∀ V ∈ S, d ≤ (finrank ℝ (V.map P) : ℝ) + h V)
    (hb : ∀ L, (∃ V ∈ S, (finrank ℝ (V.map (P.prod L)) : ℝ) + h V = e L) ∧
      ∀ V ∈ S, e L ≤ (finrank ℝ (V.map (P.prod L)) : ℝ) + h V) :
    (d = finrank ℝ P.range ∧
      ∀ L : Y →ₗ[ℝ] ℝ, ¬ P.ker ≤ L.ker → d < e L) ↔
    ∀ V ∈ S, h V < (finrank ℝ Y : ℝ) - finrank ℝ V →
      (finrank ℝ P.range : ℝ) < finrank ℝ (V.map P) + h V :=
  strict_tests S ht hz P e ha hb

end Strict

section LinearTargets

open MeasureTheory SimilarityDimension ResonantClocks.CodedEscape
open ResonantClocks.GenericRank ResonantClocks.Sublevel ResonantClocks.LabelPrice

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))

variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable (H : Set (Y →ₗ[ℝ] Y))

variable {J : Type*} [Fintype J] {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → X j n → Y) (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)

/-- The generic least kernel and exceptional set precede the choice of
both the additional target and the map. Only the joint rank objective is
used for the extra observation, so its target can be any real module. -/
theorem all_linear_targets (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω) (hm : law D Ω ≠ 0)
    (P : (∀ i, E i) → Y →ₗ[ℝ] Z)
    (hP : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω)
    {h : Submodule ℝ Y → ℝ} (hl : HasPrices H B μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n)
    (d : (∀ i, E i) → ℝ) (ha : ∀ x ∈ Ω, attains H (value (P x) h) (d x)) :
    ∃ (U : Submodule ℝ Y) (s : ℝ), attains H (genericValue Ω P h) s ∧
      leastKernel H (genericValue Ω P h) s U ∧ (∀ x ∈ Ω, d x ≤ s) ∧
      ∀ᵐ x ∂(law D).restrict Ω, d x = s ∧ leastKernel H (value (P x) h) (d x) U ∧
        ∀ (T : Type*) [AddCommGroup T] [Module ℝ T] (L : Y →ₗ[ℝ] T) (e : ℝ),
          attains H (fun V => (finrank ℝ (V.map ((P x).prod L)) : ℝ) + h V) e →
          (e = s ↔ U ⊓ (P x).ker ≤ L.ker) := by
  obtain ⟨U, s, hb, hc, hub, he⟩ :=
    canonical_observation (T := ℝ) D H B μ time hf ho hΩ hm P hP hl ht d ha
  refine ⟨U, s, hb, hc, hub, ?_⟩
  filter_upwards [he, ae_restrict_mem ho.measurableSet] with x hx hmem
  refine ⟨hx.1, hx.2.1, ?_⟩
  intro T _ _ L e hg
  rw [← hx.1]
  exact joint_price (P x) L (ha x hmem) hg hx.2.1

#print axioms all_linear_targets

end LinearTargets

variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] [∀ j, FiniteDimensional ℝ (Y j)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j)) {W A : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → A j n → Y j)
    (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {q h : ∀ j, Submodule ℝ (Y j) → ℝ}
    {Ω : Set X} (e : (∀ j, Y j) ≃ₗ[ℝ] X) (G : X → Z)

theorem one_kernel_for_all_observations (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hg : AnalyticOnNhd ℝ G Ω)
    (hl : ClassRates H B μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n) (hq : Nested H q h)
    {d : ℝ} (ha : classMinimum H q (fun V =>
      ⨆ x : Ω, finrank ℝ (V.map ((fderiv ℝ G x.val).toLinearMap.comp e.toLinearMap))) d) :
    ∃ U : ∀ j, Submodule ℝ (Y j), (∀ j (g : Y j ≃ₗ[ℝ] Y j), g ∈ H j → (U j).map g.toLinearMap = U j) ∧
      ∀ F : X → T, AnalyticOnNhd ℝ F Ω → ∀ b : ℝ,
        classMinimum H q (fun V => ⨆ x : Ω, finrank ℝ
          (V.map ((fderiv ℝ (fun z => (G z,F z)) x.val).toLinearMap.comp e.toLinearMap))) b →
        (b = d ↔ ∃ S : Set X, S ⊆ Ω ∧ IsOpen S ∧ S.Nonempty ∧
          ∀ x ∈ S, ∀ v : ∀ j, Y j, (∀ j, v j ∈ U j) →
            fderiv ℝ G x (e v) = 0 → fderiv ℝ F x (e v) = 0) := by
  obtain ⟨U,hu,_,_,hf⟩ := class_closure (T := T) H B μ time e G ho hΩ hg hl ht hq ha
  exact ⟨U,hu,hf⟩

#print axioms ignore_full_cost
#print axioms one_kernel_for_all_observations
#print axioms ResonantClocks.LabelTests.canonical_observation
#print axioms ResonantClocks.LabelTests.free_row_count

end ResonantClocks.Statements
