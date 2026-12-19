import ChainDynamics.Strong
import AnalyticSpectrum.Uncross.Sharp

/-! The topology-free short flag theorem. Finite input support allows
arbitrary real submodular tests. With general input support, measurability
and integrability only with respect to the initial law suffice. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X]

theorem atomic_integral [MeasurableSingletonClass X] (μ : ProbabilityMeasure X)
    {s : Finset X} (hs : (s : Set X) ∈ ae (μ : Measure X)) (f : X → ℝ) :
    (∫ x, f x ∂(μ : Measure X)) = ∑ x ∈ s, (μ : Measure X).real {x} * f x := by
  have hi : IntegrableOn f (s : Set X) (μ : Measure X) := IntegrableOn.finset
  have h := setIntegral_finset s hi
  have hrest : (μ : Measure X).restrict (s : Set X) = (μ : Measure X) :=
    Measure.restrict_eq_self_of_ae_mem hs
  rw [hrest] at h
  simpa only [smul_eq_mul] using h

variable [Lattice X] [OrderTop X] {D : Dimension X} (P : Profile D) {J : Type*}

/-- A common finite chain is selected by the dynamics independently of
the family of functions. Only the final tie compression uses the family. -/
theorem Profile.dynamic_short_flag (op : Operations X) (hd : Measurable D.dim)
    (μ : ProbabilityMeasure X) (g : J → X → ℝ)
    (hi : FinitelyCarried (μ : Measure X) ∨
      ∀ i, Measurable (g i) ∧ Integrable (g i) (μ : Measure X))
    (hs : ∀ i, Submodular (g i)) (hp : ∀ i, P.Compatible (g i)) :
    ∃ t : Finset X, ∃ b : X → ℝ, ShortFlag P t b ∧
      ∀ i, ∑ y ∈ t, b y * g i y ≤ ∫ x, g i x ∂(μ : Measure X) := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  obtain ⟨ν, s, hl, _⟩ := D.variation_limit op μ hd
  let w : X → ℝ := fun x => (ν : Measure X).real {x}
  have hw : ∀ x ∈ s, 0 ≤ w x := fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨t, b, _, ht, ht'⟩ := P.shorten s w hl.ordered hw (total_atoms ν s hl.full) g hp
  refine ⟨t, b, ht, fun i => (ht' i).trans ?_⟩
  dsimp only [w]
  rw [← atomic_integral ν hl.full]
  rcases hi with hμ | h
  · exact hl.improves_finite D hμ (hs i)
  · exact hl.improves_integrable D (h i).1 (hs i) (h i).2

theorem Profile.measurable_short_flag (op : Operations X) (hd : Measurable D.dim)
    (μ : ProbabilityMeasure X) (g : J → X → ℝ) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, ∃ a b : ℝ, (∀ x, a ≤ g i x) ∧ (∀ x, g i x ≤ b))
    (hs : ∀ i, Submodular (g i)) (hp : ∀ i, P.Compatible (g i)) :
    ∃ t : Finset X, ∃ b : X → ℝ, ShortFlag P t b ∧
      ∀ i, ∑ y ∈ t, b y * g i y ≤ ∫ x, g i x ∂(μ : Measure X) := by
  refine P.dynamic_short_flag op hd μ g (Or.inr fun i => ⟨hg i, ?_⟩) hs hp
  obtain ⟨a, b, ha, hb'⟩ := hb i
  exact bounded_integrable (hg i) ha hb' _

end AnalyticSpectrum.Uncross
