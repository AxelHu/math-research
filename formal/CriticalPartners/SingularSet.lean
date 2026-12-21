import Mathlib

/-! The necessary descriptive condition in Theorem 4.2.
We use complementary small masses, so the reference measure may be infinite. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace CriticalPartners.Parameters

variable {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]

theorem singular_iff_small_open (μ ν : Measure Y) [Measure.OuterRegular ν]
    (δ : ℕ → ℝ≥0∞) (hδ : ∀ n, 0 < δ n) (hfin : ∑' n, δ n ≠ ∞) :
    μ ⟂ₘ ν ↔ ∀ n, ∃ O : Set Y, IsOpen O ∧ ν O < δ n ∧ μ Oᶜ < δ n := by
  constructor
  · intro h n
    obtain ⟨s, _, hν, hμ⟩ := h.symm
    obtain ⟨O, hs, hO, hsmall⟩ :=
      s.exists_isOpen_lt_of_lt (δ n) (hν ▸ hδ n : ν s < δ n)
    refine ⟨O, hO, hsmall, ?_⟩
    exact (measure_mono (compl_subset_compl.mpr hs) : μ Oᶜ ≤ μ sᶜ).trans_lt
      (by rw [hμ]; exact hδ n)
  · intro h
    choose O _ hν hμ using h
    have hz : ν (limsup O atTop) = 0 :=
      measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hfin
        (ENNReal.tsum_le_tsum fun n => (hν n).le))
    have hz' : μ (limsup O atTop)ᶜ = 0 := by
      rw [limsup_compl]
      exact measure_liminf_atTop_eq_zero (ne_top_of_le_ne_top hfin
        (ENNReal.tsum_le_tsum fun n => (hμ n).le))
    exact Measure.MutuallySingular.mk hz' hz (by simp)

variable [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
  {X : Type*} [TopologicalSpace X]

theorem singular_parameters (f : X → ProbabilityMeasure Y) (hf : Continuous f)
    (ν : Measure Y) [Measure.OuterRegular ν] :
    IsGδ {x | (f x : Measure Y) ⟂ₘ ν} := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ε := ∞)
    ENNReal.top_ne_zero ℕ
  let G (n : ℕ) := {x | ∃ O : Set Y, IsOpen O ∧ ν O < δ n ∧ (f x : Measure Y) Oᶜ < δ n}
  have heq : {x | (f x : Measure Y) ⟂ₘ ν} = ⋂ n, G n := by
    ext x
    rw [mem_setOf_eq, mem_iInter]
    exact singular_iff_small_open _ _ δ hδ hsum.ne
  rw [heq]
  refine IsGδ.iInter fun n => IsOpen.isGδ ?_
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨O, hO, hν, hsmall⟩
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (hf.tendsto x) hO.isClosed_compl
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hsmall)] with y hy
  exact ⟨O, hO, hν, hy⟩

end CriticalPartners.Parameters
