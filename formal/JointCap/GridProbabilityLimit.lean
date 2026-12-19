import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A single weak cluster probability carries all eventual upper
bounds on open sets. The index filter need not be countable. -/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace JointCap

variable {V ι : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
  {X : Set V} {L : Filter ι} [L.NeBot]

/-- All approximating probabilities are carried by a common compact
set. The cluster point is chosen before the open set or its bound. -/
theorem compact_probability_cluster (hX : IsCompact X) (m : ι → Measure V)
    (hp : ∀ n, IsProbabilityMeasure (m n)) (hs : ∀ n, ∀ᵐ x ∂m n, x ∈ X) :
    ∃ ν : ProbabilityMeasure V,
      ClusterPt ν (Filter.map (fun n => (⟨m n, hp n⟩ : ProbabilityMeasure V)) L) ∧
      (∀ᵐ x ∂(ν : Measure V), x ∈ X) ∧
      ∀ U : Set V, IsOpen U → ∀ M : ℝ, (∀ᶠ n in L, (m n).real U ≤ M) →
        (ν : Measure V).real U ≤ M := by
  let p : ι → ProbabilityMeasure V := fun n => (⟨m n, hp n⟩ : ProbabilityMeasure V)
  have hc : IsCompact (closure (Set.range p)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε _
    refine ⟨X, hX, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change m i Xᶜ ≤ ε
    exact (show m i Xᶜ = 0 from ae_iff.mp (hs i)).trans_le (zero_le _)
  have hm : ∀ᶠ μ : ProbabilityMeasure V in Filter.map p L, μ ∈ closure (Set.range p) :=
    eventually_map.mpr (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n))
  obtain ⟨ν, _, hν⟩ := hc.exists_clusterPt (le_principal_iff.mpr hm)
  let l := 𝓝 ν ⊓ Filter.map p L
  haveI : l.NeBot := hν
  have ht : Tendsto (fun μ : ProbabilityMeasure V => μ) l (𝓝 ν) :=
    tendsto_id.mono_left inf_le_left
  have hbound (U : Set V) (hU : IsOpen U) (M : ℝ≥0∞)
      (h : ∀ᶠ n in L, m n U ≤ M) : (ν : Measure V) U ≤ M := by
    have he : ∀ᶠ μ : ProbabilityMeasure V in Filter.map p L, (μ : Measure V) U ≤ M := by
      rw [eventually_map]
      exact h
    have he' : ∀ᶠ μ : ProbabilityMeasure V in l, (μ : Measure V) U ≤ M := he.filter_mono inf_le_right
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hU).trans
      (liminf_le_of_frequently_le' he'.frequently)
  refine ⟨ν, hν, ?_, ?_⟩
  · have he : ∀ᶠ n in L, m n Xᶜ ≤ 0 := Eventually.of_forall fun n =>
      (show m n Xᶜ = 0 from ae_iff.mp (hs n)).le
    exact ae_iff.mpr (le_antisymm (hbound Xᶜ hX.isClosed.isOpen_compl 0 he) (zero_le _))
  · intro U hU M h
    obtain ⟨n, hn⟩ := h.exists
    have hM := measureReal_nonneg.trans hn
    have he : ∀ᶠ i in L, m i U ≤ ENNReal.ofReal M := by
      filter_upwards [h] with i hi
      haveI : IsProbabilityMeasure (m i) := hp i
      exact (ENNReal.ofReal_toReal (measure_ne_top (m i) U)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hi)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound U hU _ he)).trans_eq
      (ENNReal.toReal_ofReal hM)

end JointCap
