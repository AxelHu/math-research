import ChainDynamics.Motion
import ChainDynamics.Control

/-! A direct limit in total variation. No compactness or topology on X,
and no semicontinuity of the objective, is involved. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [MeasurableSpace X]

structure ChainLimit (op : Operations X) (μ ν : ProbabilityMeasure X) (s : Finset X) : Prop where
  ordered : Ordered (s : Set X)
  full : (s : Set X) ∈ ae (ν : Measure X)
  positive : ∀ x ∈ s, 0 < (ν : Measure X) {x}
  rate : Tendsto (op.remaining μ) atTop (𝓝 0)
  event : ∀ (n : ℕ) (u : Set X),
    |(op.iterate μ n : Measure X).real u - (ν : Measure X).real u| ≤ op.remaining μ n
  pair : ∀ (n : ℕ) (u : Set (X × X)),
    |((op.iterate μ n : Measure X).prod (op.iterate μ n : Measure X)).real u -
      ((ν : Measure X).prod (ν : Measure X)).real u| ≤ 2 * op.remaining μ n
  integral : ∀ (n : ℕ) (f : X → ℝ) (a b : ℝ), Measurable f →
    (∀ x, a ≤ f x) → (∀ x, f x ≤ b) →
    |(∫ x, f x ∂(op.iterate μ n : Measure X)) - (∫ x, f x ∂(ν : Measure X))| ≤
      op.remaining μ n * (b - a)

namespace Dimension

variable [OrderTop X] (D : Dimension X) (op : Operations X) (μ : ProbabilityMeasure X)

theorem variation_limit (hd : Measurable D.dim) :
    ∃ ν : ProbabilityMeasure X, ∃ s : Finset X, ChainLimit op μ ν s ∧ s.card ≤ D.dim ⊤ + 1 := by
  have h := D.as_transfer op μ hd
  obtain ⟨ν, hν⟩ := h.limit_exists
  have he (n : ℕ) (u : Set X) :
      |(op.iterate μ n : Measure X).real u - (ν : Measure X).real u| ≤ op.remaining μ n := by
    rw [← op.remaining_eq]
    exact h.event_bound (hν n) u
  have hp (n : ℕ) (u : Set (X × X)) :
      |((op.iterate μ n : Measure X).prod (op.iterate μ n : Measure X)).real u -
        ((ν : Measure X).prod (ν : Measure X)).real u| ≤ 2 * op.remaining μ n := by
    rw [← op.remaining_eq]
    exact h.pair_bound (hν n) u
  have ht := D.remaining_tendsto op μ hd
  have h₀ := (D.summable_crossing op μ hd).tendsto_atTop_zero
  let ρ := (ν : Measure X).prod (ν : Measure X)
  have hz : ρ.real (crossings X) ≤ 0 := by
    have hl : Tendsto (fun n => op.crossingProbability μ n + 2 * op.remaining μ n)
        atTop (𝓝 0) := by
      simpa using h₀.add (ht.const_mul 2)
    apply ge_of_tendsto' hl
    intro n
    have ha : |op.crossingProbability μ n - ρ.real (crossings X)| ≤ 2 * op.remaining μ n :=
      hp n (crossings X)
    linarith [(abs_le.mp ha).1]
  have hzero : ρ (crossings X) = 0 := by
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hz ENNReal.toReal_nonneg)
      |>.resolve_right (measure_ne_top _ _)
  obtain ⟨s, ho, hfull, hpos⟩ := D.atomic_flag ν (ae_iff.mpr hzero)
  refine ⟨ν, s, ⟨ho, hfull, hpos, ht, he, hp, ?_⟩, ?_⟩
  · intro n f a b hf ha hb
    rw [← op.remaining_eq]
    exact h.integral_bound (hν n) hf ha hb
  · exact ho.card_le D.strict.monotone (fun _ _ _ _ hxy => D.strict hxy)

end Dimension

namespace ChainLimit

variable {op : Operations X} {μ ν : ProbabilityMeasure X} {s : Finset X}
    (h : ChainLimit op μ ν s)

include h

theorem total_variation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Set X,
      |(op.iterate μ n : Measure X).real u - (ν : Measure X).real u| < ε := by
  filter_upwards [h.rate.eventually (Iio_mem_nhds hε)] with n hn
  exact fun u => (h.event n u).trans_lt hn

theorem improves {f : X → ℝ} {a b : ℝ} (hf : Measurable f)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) (hs : Submodular f) :
    (∫ x, f x ∂(ν : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  have hi : Test f := fun ξ _ => bounded_integrable hf ha hb ξ
  have hl : Tendsto (fun n => (∫ x, f x ∂(μ : Measure X)) + op.remaining μ n * (b - a))
      atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
    simpa using (h.rate.mul_const (b - a)).const_add (∫ x, f x ∂(μ : Measure X))
  apply ge_of_tendsto' hl
  intro n
  linarith [op.iterate_le μ hi hs n, (abs_le.mp (h.integral n f a b hf ha hb)).1]

theorem outside (n : ℕ) :
    (op.iterate μ n : Measure X).real (s : Set X)ᶜ ≤ op.remaining μ n := by
  have hzero : (ν : Measure X) (s : Set X)ᶜ = 0 := h.full
  have hzero' : (ν : Measure X).real (s : Set X)ᶜ = 0 := by rw [measureReal_def, hzero]; simp
  have hb := h.event n (s : Set X)ᶜ
  rw [hzero', sub_zero] at hb
  exact (le_abs_self _).trans hb

end ChainLimit

end AnalyticSpectrum.Uncross
