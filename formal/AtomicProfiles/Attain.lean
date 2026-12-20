import AtomicProfiles.Grid
import AtomicProfiles.Uniform

/-! The zero-error endpoint is attained on each full shifted grid. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds ProbabilityTheory

variable {b m : ℕ} {ω : ℂ}

theorem grid_attains (hb : 2 ≤ b) (hm : 0 < m) (hω : ω^(b-1) = 1) :
    let μ := uniformOn (Grid b m ω)
    IsProbabilityMeasure μ ∧ MeasurePreserving (times b) μ μ ∧
      μ.support = Grid b m ω ∧ μ.support.Finite ∧ μ.support.ncard = b^m-1 ∧
      bestSq μ (times b) first m = 0 := by
  let μ := uniformOn (Grid b m ω)
  obtain ⟨hs, hc⟩ := grid_size hb hm hω
  have hn : (Grid b m ω).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hc]
    exact (Nat.sub_pos_of_lt (one_lt_pow₀ hb hm.ne')).ne'
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn hs hn
  have ht : Measurable (times b) := (continuous_nsmul b).measurable
  have h : MeasurePreserving (times b) μ μ :=
    uniform_preserving hs ht (grid_injective hb hm hω) (grid_forward hb hω)
  have hs' : μ.support = Grid b m ω := uniform_support hs
  refine ⟨inferInstance, h, hs', hs'.symm ▸ hs, ?_, ?_⟩
  · change μ.support.ncard = _
    rw [hs', hc]
  · apply twisted_best_zero hm (phase_unit hb hω) h (first_coordinate hb h).mem
    have hsμ : Grid b m ω ∈ ae μ := hs' ▸ μ.support_mem_ae
    filter_upwards [hsμ] with x hx
    exact grid_shift hb hx

end AtomicProfiles
