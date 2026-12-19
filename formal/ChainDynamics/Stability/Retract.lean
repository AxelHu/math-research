import ChainDynamics.Stability.Contract

/-! A canonical retraction onto chain laws. It is nonexpansive for
the rank distance and d-Lipschitz for total variation. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X]

theorem eq_of_tv_zero {μ ν : ProbabilityMeasure X} (hz : tv μ ν = 0) : μ = ν := by
  apply Subtype.ext
  ext U hU
  have h := event_le_tv μ ν hU
  rw [hz, abs_nonpos_iff, sub_eq_zero] at h
  change (μ : Measure X) U = (ν : Measure X) U
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ : Measure X) U)
    (measure_ne_top (ν : Measure X) U)).mp h

variable [Lattice X] [OrderTop X]

namespace Dimension

variable (D : Dimension X) (op : Operations X) (μ ν : ProbabilityMeasure X)

theorem rankDistance_triangle (η : ProbabilityMeasure X) :
    D.rankDistance μ η ≤ D.rankDistance μ ν + D.rankDistance ν η := by
  apply D.rankDistance_le
  intro f hf
  exact (abs_sub_le _ (∫ x, f x ∂(ν : Measure X)) _).trans
    (add_le_add (D.bound_rankDistance μ ν f hf) (D.bound_rankDistance ν η f hf))

def retract (D : Dimension X) (op : Operations X) (hd : Measurable D.dim)
    (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  Classical.choose (D.variation_limit op μ hd)

theorem retract_limit (hd : Measurable D.dim) :
    ∃ s : Finset X, ChainLimit op μ (D.retract op hd μ) s ∧ s.card ≤ D.dim ⊤ + 1 :=
  Classical.choose_spec (D.variation_limit op μ hd)

theorem retract_fixed (hd : Measurable D.dim) {t : Finset X}
    (ho : Ordered (t : Set X)) (ht : (t : Set X) ∈ ae (μ : Measure X)) :
    D.retract op hd μ = μ := by
  obtain ⟨_, h, _⟩ := D.retract_limit op μ hd
  have hz : (μ : Measure X).real (t : Set X)ᶜ = 0 := by
    rw [measureReal_def, show (μ : Measure X) (t : Set X)ᶜ = 0 from ht, ENNReal.toReal_zero]
  have he := (h.tv_le_remaining 0).trans (D.remaining_le_chain op μ hd 0 ho)
  rw [op.iterate_zero, hz, mul_zero] at he
  exact (eq_of_tv_zero (le_antisymm he (tv_nonneg _ _))).symm

theorem retract_idempotent (hd : Measurable D.dim) :
    D.retract op hd (D.retract op hd μ) = D.retract op hd μ := by
  obtain ⟨_, h, _⟩ := D.retract_limit op μ hd
  exact D.retract_fixed op _ hd h.ordered h.full

theorem rankDistance_retract (hd : Measurable D.dim) :
    D.rankDistance (D.retract op hd μ) (D.retract op hd ν) ≤ D.rankDistance μ ν := by
  obtain ⟨_, hμ, _⟩ := D.retract_limit op μ hd
  obtain ⟨_, hν, _⟩ := D.retract_limit op ν hd
  let d := (D.dim ⊤ : ℝ)
  have ht : Tendsto (fun n => d * op.remaining μ n + (D.rankDistance μ ν +
      d * op.remaining ν n)) atTop (𝓝 (D.rankDistance μ ν)) := by
    simpa using (hμ.rate.const_mul d).add ((hν.rate.const_mul d).const_add (D.rankDistance μ ν))
  apply ge_of_tendsto' ht
  intro n
  have h₁ : D.rankDistance (D.retract op hd μ) (op.iterate μ n) ≤ d * op.remaining μ n := by
    apply (D.rankDistance_le_tv _ _).trans
    rw [tv_comm]
    exact mul_le_mul_of_nonneg_left (hμ.tv_le_remaining n) (Nat.cast_nonneg _)
  have h₂ : D.rankDistance (op.iterate ν n) (D.retract op hd ν) ≤ d * op.remaining ν n :=
    (D.rankDistance_le_tv _ _).trans
      (mul_le_mul_of_nonneg_left (hν.tv_le_remaining n) (Nat.cast_nonneg _))
  exact (D.rankDistance_triangle _ (op.iterate μ n) _).trans (add_le_add h₁
    ((D.rankDistance_triangle _ (op.iterate ν n) _).trans
      (add_le_add (D.rankDistance_iterate μ ν op n) h₂)))

theorem tv_retract (hd : Measurable D.dim) :
    tv (D.retract op hd μ) (D.retract op hd ν) ≤ (D.dim ⊤ : ℝ) * tv μ ν :=
  (D.tv_le_rankDistance _ _).trans
    ((D.rankDistance_retract op μ ν hd).trans (D.rankDistance_le_tv μ ν))

end Dimension

end AnalyticSpectrum.Uncross
