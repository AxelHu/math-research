import ChainDynamics.Main
import ChainDynamics.Variation
import ChainDynamics.Sharp

/-! Quantitative uncrossing with one common improving chain, nearest
chain comparison, bounded path length and a sharp four-point example. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]

namespace ChainLimit

variable {op : Operations X} {μ ν : ProbabilityMeasure X} {s : Finset X}
    (h : ChainLimit op μ ν s) (D : Dimension X)

include h

/-- The distance from the current law to the limiting law differs
from the distance to a best chain law by at most a rank factor. -/
theorem nearest_comparison (hd : Measurable D.dim) (n : ℕ) :
    ∃ (t : Finset X) (ξ : ProbabilityMeasure X),
      Ordered (t : Set X) ∧ (t : Set X) ∈ ae (ξ : Measure X) ∧
      tv (op.iterate μ n) ξ = (op.iterate μ n : Measure X).real (t : Set X)ᶜ ∧
      (∀ (u : Finset X) (ζ : ProbabilityMeasure X), Ordered (u : Set X) →
        (u : Set X) ∈ ae (ζ : Measure X) → tv (op.iterate μ n) ξ ≤ tv (op.iterate μ n) ζ) ∧
      tv (op.iterate μ n) ξ ≤ tv (op.iterate μ n) ν ∧
      tv (op.iterate μ n) ν ≤ op.remaining μ n ∧
      op.remaining μ n ≤ 2 * (tentSum (D.dim ⊤) : ℝ) * tv (op.iterate μ n) ξ := by
  obtain ⟨t, ξ, ho, hf, he, hmin, _, _⟩ := D.nearest_tv op (op.iterate μ n) hd
  refine ⟨t, ξ, ho, hf, he, hmin, hmin s ν h.ordered h.full, h.tv_le_remaining n, ?_⟩
  rw [he]
  exact D.remaining_le_chain op μ hd n ho

theorem rank_two (hd : Measurable D.dim) (h₂ : D.dim ⊤ = 2) (n : ℕ) :
    tv (op.iterate μ n) ν = (∑' i, op.movement μ (i + n)) ∧
      tv (op.iterate μ n) ν = op.remaining μ n := by
  obtain ⟨h₁, h₂', h₃⟩ := h.tail_variation D hd n
  rw [h₂, show tentSum 2 = 1 by decide, Nat.cast_one, one_mul] at h₃
  exact ⟨le_antisymm h₁ (h₂'.trans h₃), le_antisymm (h₁.trans h₂') h₃⟩

end ChainLimit

/-- The output law is chosen before the objective function. No topology
or countability property of the lattice is assumed. -/
theorem Dimension.quantitative_uncrossing (D : Dimension X) (op : Operations X)
    (hd : Measurable D.dim) (μ : ProbabilityMeasure X) :
    ∃ ν : ProbabilityMeasure X, ∃ s : Finset X,
      ChainLimit op μ ν s ∧ s.card ≤ D.dim ⊤ + 1 ∧
      (∀ f : X → ℝ, Submodular f →
        (FinitelyCarried (μ : Measure X) ∨ Measurable f ∧ Integrable f (μ : Measure X)) →
        (∫ x, f x ∂(ν : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X)) ∧
      Antitone (op.crossingProbability μ) ∧
      (∀ n : ℕ, tv (op.iterate μ n) ν ≤ op.remaining μ n ∧
        op.remaining μ n ≤ D.rateConstant / ((n : ℝ) + 1) ∧
        op.movement μ n ≤ op.crossingProbability μ n ∧
        op.crossingProbability μ n ≤ 4 * D.rateConstant / ((n : ℝ) + 1) ^ 2 ∧
        (∑' i, op.movement μ (i + n)) ≤ op.remaining μ n ∧
        op.remaining μ n ≤ (tentSum (D.dim ⊤) : ℝ) * tv (op.iterate μ n) ν) := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  obtain ⟨ν, s, h, hs⟩ := D.variation_limit op μ hd
  refine ⟨ν, s, h, hs, ?_, op.crossing_antitone μ (D.measurable_crossings op hd), ?_⟩
  · intro f hf hi
    rcases hi with hμ | ⟨hm, hi⟩
    · exact h.improves_finite D hμ hf
    · exact h.improves_integrable D hm hf hi
  · intro n
    exact ⟨h.tv_le_remaining n, D.remaining_rate op μ hd n, op.movement_le μ n,
      D.crossing_rate op μ hd n, (h.tail_variation D hd n).2⟩

end AnalyticSpectrum.Uncross

namespace AnalyticSpectrum.Uncross.Diamond

open MeasureTheory Filter Topology

theorem sharp_variation :
    ∃ ν : ProbabilityMeasure X, ∃ s : Finset X, ChainLimit op start ν s ∧
      (∀ n : ℕ, tv (law n) ν = 2 * r n ∧ 1 / ((n : ℝ) + 1) ≤ tv (law n) ν ∧
        op.movement start n = op.crossingProbability start n ∧ 0 < op.movement start n) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * tv (law n) ν) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * op.movement start n) atTop (𝓝 2) := by
  obtain ⟨ν, s, h, hn, ht, hp⟩ := sharp_orbit
  have he (n : ℕ) : tv (law n) ν = 2 * r n := (hn n).1.csSup_eq
  have hm (n : ℕ) : op.movement start n = op.crossingProbability start n := by
    unfold Operations.movement
    rw [tv_comm]
    exact (hn n).2.2.1.csSup_eq
  refine ⟨ν, s, h, ?_, ?_, ?_⟩
  · intro n
    rw [he, hm]
    exact ⟨rfl, (hn n).2.1, rfl, (hn n).2.2.2.1⟩
  · simp_rw [he]
    exact ht
  · simp_rw [hm]
    exact hp

end AnalyticSpectrum.Uncross.Diamond
