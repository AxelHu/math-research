import RankTwoDynamics.TopPair

/-! Replacement of the internal restriction by two prescribed masses.
The total variation estimate uses the complement of each event to
turn a one-sided bound into an absolute one. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (μ ν : ProbabilityMeasure X)

def Close (d : ℝ) : Prop :=
  ∀ U : Set X, MeasurableSet U → |(μ : Measure X).real U - (ν : Measure X).real U| ≤ d

theorem close_of_lower {d : ℝ}
    (hb : ∀ U : Set X, MeasurableSet U → (ν : Measure X).real U - (μ : Measure X).real U ≤ d) :
    Close μ ν d := by
  intro U hU
  have hh := hb Uᶜ hU.compl
  rw [measureReal_compl hU, measureReal_compl hU, probReal_univ, probReal_univ] at hh
  rw [abs_le]
  constructor <;> linarith only [hh, hb U hU]

variable [Lattice X] [OrderTop X] (D : Dimension X) (op : Operations X)

def Replaces (x y : X) (a b : ℝ) : Prop :=
  ∀ U : Set X, MeasurableSet U → (ν : Measure X).real U =
    (μ : Measure X).real (U \ interiorSet D) + a * bit U x + b * bit U y

theorem replace_exists (hd : Measurable D.dim) (x y : X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = internal D μ) :
    ∃ ν : ProbabilityMeasure X, Replaces μ ν D x y a b := by
  let ρ := (μ : Measure X).restrict (interiorSet D)ᶜ +
    ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y
  have hi := interior_measurable D hd
  have he : IsProbabilityMeasure ρ := by
    constructor
    unfold ρ
    rw [Measure.add_apply, Measure.add_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one, add_assoc, ← ENNReal.ofReal_add ha hb, hs,
      internal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      add_comm, measure_add_measure_compl hi, measure_univ]
  refine ⟨⟨ρ, he⟩, ?_⟩
  intro U hU
  change ρ.real U = _
  unfold ρ
  rw [measureReal_def, Measure.add_apply, Measure.add_apply, Measure.restrict_apply hU,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    Measure.dirac_apply' _ hU, Measure.dirac_apply' _ hU]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
    simp [hx, hy, bit, Set.diff_eq, measureReal_def]

theorem replace_internal (hd : Measurable D.dim) {x y : X}
    (hx : x ∈ interiorSet D) (hy : y ∈ interiorSet D) {a b : ℝ}
    (hh : Replaces μ ν D x y a b) :
    internal D ν = a+b := by
  rw [internal, hh _ (interior_measurable D hd), Set.diff_self, measureReal_empty,
    bit, Set.indicator_of_mem hx, Set.indicator_of_mem hy, zero_add, mul_one, mul_one]

include op in
theorem replace_points (hd : Measurable D.dim) {x y : X}
    (hx : x ∈ interiorSet D) (hy : y ∈ interiorSet D) (hne : x ≠ y) {a b : ℝ}
    (hh : Replaces μ ν D x y a b) :
    point ν x = a ∧ point ν y = b := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  constructor
  · rw [point, hh _ (measurableSet_singleton x),
      Set.diff_eq_empty.mpr (Set.singleton_subset_iff.mpr hx), measureReal_empty]
    simp [bit, hne.symm]
  rw [point, hh _ (measurableSet_singleton y),
    Set.diff_eq_empty.mpr (Set.singleton_subset_iff.mpr hy), measureReal_empty]
  simp [bit, hne]

include op in
theorem replace_close (hd : Measurable D.dim) {x y : X}
    (hx : x ∈ interiorSet D) (hy : y ∈ interiorSet D) (hne : x ≠ y) {a b d : ℝ}
    (hh : Replaces μ ν D x y a b) (hn : 0 ≤ d) (ha : a - point μ x ≤ d)
    (hb : b - point μ y ≤ d) (hab : a + b - point μ x - point μ y ≤ d) :
    Close μ ν d := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  apply close_of_lower
  intro U hU
  rw [hh U hU, ← measureReal_inter_add_diff (μ := (μ : Measure X)) (s := U)
    (interior_measurable D hd)]
  have hlow (z : X) (hz : z ∈ interiorSet D) (hu : z ∈ U) :
      point μ z ≤ (μ : Measure X).real (U ∩ interiorSet D) :=
    measureReal_mono (Set.singleton_subset_iff.mpr ⟨hu, hz⟩)
  by_cases h₁ : x ∈ U
  · rw [bit, Set.indicator_of_mem h₁, mul_one]
    by_cases h₂ : y ∈ U
    · rw [Set.indicator_of_mem h₂, mul_one]
      have hs : ({x} : Set X) ∪ {y} ⊆ U ∩ interiorSet D :=
        Set.union_subset (Set.singleton_subset_iff.mpr ⟨h₁, hx⟩)
          (Set.singleton_subset_iff.mpr ⟨h₂, hy⟩)
      have hu := measureReal_mono (μ := (μ : Measure X)) hs
      rw [measureReal_union (by simp [hne] : Disjoint ({x} : Set X) {y})
        (measurableSet_singleton y)] at hu
      change point μ x + point μ y ≤ _ at hu
      linarith only [hu, hab]
    rw [Set.indicator_of_notMem h₂, mul_zero]
    linarith only [hlow x hx h₁, ha]
  rw [bit, Set.indicator_of_notMem h₁, mul_zero]
  by_cases h₂ : y ∈ U
  · rw [Set.indicator_of_mem h₂, mul_one]
    linarith only [hlow y hy h₂, hb]
  rw [Set.indicator_of_notMem h₂, mul_zero]
  have hz : 0 ≤ (μ : Measure X).real (U ∩ interiorSet D) := ENNReal.toReal_nonneg
  linarith only [hz, hn]

end LinearRate.RankTwo
