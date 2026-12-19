import ResonantClocks.AnalyticSpace
import ResonantClocks.UniformSublevels

/-! Lemma labelled "analytic" in paper 164. The domain need only be
preconnected since the analytic hypothesis already supplies neighborhoods. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open scoped ENNReal

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))


open Metric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Any norm on a finite-dimensional space of analytic functions.
Injectivity is only required after restriction to the analytic domain. -/
theorem unit_sphere (hf : ∀ i, (D i).Full) {Ω K : Set (∀ i, E i)}
    (hΩ : IsPreconnected Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (F : P →ₗ[ℝ] ((∀ i, E i) → ℝ)) (hF : ∀ p, AnalyticOnNhd ℝ (F p) Ω)
    (hinj : ∀ p, p ≠ 0 → ∃ y ∈ Ω, F p y ≠ 0) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ p : P, ‖p‖ = 1 → ∀ u : ℝ, 0 < u →
      (law D).real {x ∈ K | |F p x| ≤ u} ≤ C * u^α := by
  let T := sphere (0 : P) 1
  have hnz : ∀ p ∈ T, ∃ y ∈ Ω, evaluation F y p ≠ 0 := by
    intro p hp
    have hp' := mem_sphere_zero_iff_norm.mp hp
    exact hinj p (norm_pos_iff.mp (hp' ▸ one_pos))
  obtain ⟨c,hc,h⟩ := compact_exponential D hf hΩ (evaluation_analytic hF) hK hk
    (isCompact_sphere _ _) hnz
  let S (p : T) (u : ℝ) := {x ∈ K | |F p x| ≤ u}
  have hu : ∀ᶠ t : ℝ in atTop, ∀ p : T, (law D).real (S p (exp (-t))) ≤ exp (-(c*t)) := by
    filter_upwards [h] with t ht
    intro p
    have hp : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    simpa only [S,evaluation_apply,Real.norm_eq_abs] using ht p p.property hp.le
  obtain ⟨C,hC,hh⟩ := power_of_exponential (law D) S hc hu
  exact ⟨C,c,hC,hc,fun p hp => hh ⟨p,mem_sphere_zero_iff_norm.mpr hp⟩⟩

end ResonantClocks.Sublevel
