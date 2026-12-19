import ChainDynamics.Stability.Marginals
import ChainDynamics.Theorem

/-! Both constants are attained for every admissible rank. Positions
are indexed from zero. Thus the negative positions are the even
coordinates in the one-based notation of the paper. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Boolean

open MeasureTheory Finset

variable {d : ℕ}

/-- The initial discrepancy is strictly positive, and the retraction
expands it by exactly the rank span. -/
theorem sharp_lipschitz (hd' : 1 ≤ d) :
    tv (law (positive d)) (law (negative d)) = delta d ∧
      0 < tv (law (positive d)) (law (negative d)) ∧
      tv (output (positive d)) (output (negative d)) =
        (d : ℝ) * tv (law (positive d)) (law (negative d)) := by
  have hu := (D d).tv_retract (op d) (law (positive d)) (law (negative d)) (hd d)
  rw [top_rank] at hu
  change tv (output (positive d)) (output (negative d)) ≤ _ at hu
  have h₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd'
  have hl := le_of_mul_le_mul_left ((expansion_lower d).trans hu) h₀
  have he := le_antisymm (law_tv (positive d) (negative d)) hl
  refine ⟨he, (delta_pos d).trans_le hl, le_antisymm hu ?_⟩
  rw [he]
  exact expansion_lower d

theorem top_mem_chain (d : ℕ) : (⊤ : X d) ∈ chain d := by
  refine mem_image.mpr ⟨d, mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  apply Subtype.ext
  change range (min d d) = range d
  rw [min_self]

/-- The nearest chain distance is positive. The direct error to the
output is exactly (1 + floor(d/2)) times this minimum. -/
theorem sharp_comparison (hd' : 2 ≤ d) :
    ∃ (t : Finset (X d)) (ξ : ProbabilityMeasure (X d)),
      Ordered (t : Set (X d)) ∧ (t : Set (X d)) ∈ ae (ξ : Measure (X d)) ∧
      tv (law (negative d)) ξ = delta d ∧ 0 < tv (law (negative d)) ξ ∧
      (∀ (u : Finset (X d)) (η : ProbabilityMeasure (X d)), Ordered (u : Set (X d)) →
        (u : Set (X d)) ∈ ae (η : Measure (X d)) →
        tv (law (negative d)) ξ ≤ tv (law (negative d)) η) ∧
      tv (law (negative d)) (output (negative d)) =
        (1 + ((d / 2 : ℕ) : ℝ)) * tv (law (negative d)) ξ := by
  let μ := law (negative d)
  obtain ⟨t, ξ, ht, hξ, _, hmin, _, hc⟩ :=
    (D d).optimal_comparison μ (op d) (hd d)
  obtain ⟨η, hη, he⟩ := push_to_chain μ (top_mem_chain d)
  have hu : tv μ ξ ≤ delta d :=
    (hmin _ η (ordered_chain d) hη).trans ((tv_le he).trans (law_outside _))
  rw [top_rank] at hc
  change tv μ (output (negative d)) ≤ (1 + ((d / 2 : ℕ) : ℝ)) * tv μ ξ at hc
  have hl : delta d ≤ tv μ ξ :=
    le_of_mul_le_mul_left ((comparison_lower hd').trans hc) (by positivity)
  have hv := le_antisymm hu hl
  refine ⟨t, ξ, ht, hξ, hv, (delta_pos d).trans_le hl, hmin, le_antisymm hc ?_⟩
  change (1 + ((d / 2 : ℕ) : ℝ)) * tv μ ξ ≤ _
  rw [hv]
  exact comparison_lower hd'

end AnalyticSpectrum.Uncross.Boolean
