import ChainDynamics.Limit
import ChainDynamics.Finite

/-! Extension to initially integrable tests and arbitrary finite-input
tests. The bounded pointwise minorant agrees with the original function
on the finite limiting chain. It need not itself be submodular. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

theorem finite_minorant {f : X → ℝ} {a : ℝ} (ha : ∀ x, a ≤ f x) (s : Finset X) :
    ∃ (g : X → ℝ) (b : ℝ), Measurable g ∧ (∀ x, a ≤ g x) ∧ (∀ x, g x ≤ b) ∧
      g ≤ f ∧ ∀ x ∈ s, g x = f x := by
  classical
  let g : X → ℝ := fun x => if x ∈ s then f x else a
  obtain ⟨c, hc⟩ := (s.finite_toSet.image f).bddAbove
  refine ⟨g, max c a, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    by_cases h : a ∈ t
    · have hsub : (g ⁻¹' t)ᶜ ⊆ (s : Set X) := by
        intro x hx
        change x ∈ s
        by_contra hne
        exact hx (show g x ∈ t by simpa only [g, if_neg hne] using h)
      simpa only [compl_compl] using (s.finite_toSet.subset hsub).measurableSet.compl
    · have hsub : g ⁻¹' t ⊆ (s : Set X) := by
        intro x hx
        change x ∈ s
        by_contra hne
        exact h (by simpa only [Set.mem_preimage, g, if_neg hne] using hx)
      exact (s.finite_toSet.subset hsub).measurableSet
  · intro x
    by_cases hx : x ∈ s <;> simp [g, hx, ha x]
  · intro x
    by_cases hx : x ∈ s
    · exact (show g x = f x by simp [g, hx]).trans_le ((hc ⟨x, hx, rfl⟩).trans (le_max_left _ _))
    · simpa only [g, if_neg hx] using le_max_right c a
  · intro x
    by_cases hx : x ∈ s <;> simp [g, hx, ha x]
  · intro x hx
    simp [g, hx]

variable [Lattice X] [OrderTop X] (D : Dimension X)
    {op : Operations X} {μ ν : ProbabilityMeasure X} {s : Finset X}

namespace ChainLimit

include D in
theorem improves_of_iterates (hl : ChainLimit op μ ν s) {f : X → ℝ}
    (hs : Submodular f) (hi : ∀ n, Integrable f (op.iterate μ n : Measure X) ∧
      (∫ x, f x ∂(op.iterate μ n : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X)) :
    (∫ x, f x ∂(ν : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  obtain ⟨a, ha⟩ := D.submodular_lower_bound hs
  obtain ⟨g, b, hg, hga, hgb, hgf, he⟩ := finite_minorant ha s
  have heq : (∫ x, g x ∂(ν : Measure X)) = ∫ x, f x ∂(ν : Measure X) := by
    apply integral_congr_ae
    filter_upwards [hl.full] with x hx
    exact he x hx
  have ht : Tendsto (fun n => (∫ x, f x ∂(μ : Measure X)) + op.remaining μ n * (b - a))
      atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
    simpa using (hl.rate.mul_const (b - a)).const_add (∫ x, f x ∂(μ : Measure X))
  apply ge_of_tendsto' ht
  intro n
  have hle := integral_mono (bounded_integrable hg hga hgb (op.iterate μ n : Measure X))
    (hi n).1 hgf
  linarith [(hi n).2, (abs_le.mp (hl.integral n g a b hg hga hgb)).1]

include D in
theorem improves_integrable (hl : ChainLimit op μ ν s) {f : X → ℝ}
    (hf : Measurable f) (hs : Submodular f) (hi : Integrable f (μ : Measure X)) :
    (∫ x, f x ∂(ν : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) :=
  hl.improves_of_iterates D hs (D.integrable_iterates op μ hf hs hi)

include D in
theorem improves_finite (hl : ChainLimit op μ ν s) (hμ : FinitelyCarried (μ : Measure X))
    {f : X → ℝ} (hs : Submodular f) :
    (∫ x, f x ∂(ν : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  apply hl.improves_of_iterates D hs
  intro n
  obtain ⟨hn, he⟩ := hμ.iteration op f hs n
  exact ⟨hn.integrable f, he⟩

end ChainLimit

end AnalyticSpectrum.Uncross
