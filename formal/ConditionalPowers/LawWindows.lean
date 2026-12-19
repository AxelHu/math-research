import ConditionalPowers.EntropyLower
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Compactness is used on the space of distributions of frames.

The block length for one entropy increment must not depend on the
individual stopped prefix. It may depend on the distribution of all
prefixes at the current time. Pointwise eventual lower bounds on open
sets give a bounded choice of such a common length. -/
noncomputable section
namespace ConditionalPowers.LawWindows
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]

theorem open_mass {U : Set K} (hU : IsOpen U) (c : ℝ≥0∞) :
    IsOpen {ν : ProbabilityMeasure K | c < (ν : Measure K) U} := by
  refine isOpen_iff_mem_nhds.mpr fun ν hν => ?_
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (tendsto_id : Tendsto id (𝓝 ν) (𝓝 ν)) hU
  change c < (ν : Measure K) U at hν
  exact eventually_lt_of_lt_liminf (hν.trans_le h)

/-- For each distribution choose one good length from the same finite
list. The assertion includes all finite distributions with no bound
on the number of their atoms. -/
theorem common_length [CompactSpace K] (U : ℕ → Set K) (ho : ∀ m, IsOpen (U m))
    (h : ∀ x, ∀ᶠ m in atTop, x ∈ U m) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (M : ℕ) :
    ∃ N : ℕ, ∀ ν : ProbabilityMeasure K, ∃ m, M ≤ m ∧ m ≤ N ∧
      c < (ν : Measure K).real (U m) := by
  let V (m : ℕ) := {ν : ProbabilityMeasure K |
    M ≤ m ∧ ENNReal.ofReal c < (ν : Measure K) (U m)}
  have hv (m : ℕ) : IsOpen (V m) := by
    by_cases hm : M ≤ m
    · simpa only [V,hm,true_and] using open_mass (ho m) (ENNReal.ofReal c)
    · simp [V,hm]
  have hcover : univ ⊆ ⋃ m, V m := by
    intro ν _
    have hx := EntropyLower.measure_of_eventually_good (ν : Measure K)
      U (Eventually.of_forall h) hc'
    obtain ⟨m,hm,hq⟩ := (hx.and (eventually_ge_atTop M)).exists
    exact mem_iUnion.mpr ⟨m,hq,(ENNReal.ofReal_lt_iff_lt_toReal hc
      (measure_ne_top (ν : Measure K) _)).mpr hm⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V hv hcover
  refine ⟨S.sup id,fun ν => ?_⟩
  obtain ⟨m,hm,hν⟩ := mem_iUnion₂.mp (hS (mem_univ ν))
  exact ⟨m,hν.1,Finset.le_sup (f:=id) hm,
    (ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top _ _)).mp hν.2⟩

end ConditionalPowers.LawWindows
