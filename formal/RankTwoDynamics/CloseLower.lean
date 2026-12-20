import RankTwoDynamics.Replace
import RankTwoDynamics.TailCap

/-! Exact lower bounds on the variation distance to all laws that
give equality in the sharp rank-two estimate. The candidate law may
change the masses of both extremes. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ ν : ProbabilityMeasure X)

theorem close_nonneg {d : ℝ} (hc : Close μ ν d) : 0 ≤ d :=
  (abs_nonneg _).trans (hc _ MeasurableSet.empty)

variable [Lattice X] [OrderTop X] (D : Dimension X) (op : Operations X)

include op in
theorem close_point (hd : Measurable D.dim) {d : ℝ} (hc : Close μ ν d)
    {z : X} (hz : z ∈ interiorSet D) :
    internal D μ - point μ z - (internal D ν - point ν z) ≤ d := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hs := measurableSet_singleton z
  have hh := (abs_le.mp (hc _ ((interior_measurable D hd).diff hs))).2
  rw [measureReal_diff (Set.singleton_subset_iff.mpr hz) hs,
    measureReal_diff (Set.singleton_subset_iff.mpr hz) hs] at hh
  exact hh

include op in
theorem close_half (hd : Measurable D.dim) {d : ℝ} (hc : Close μ ν d)
    {z : X} (hz : z ∈ interiorSet D) (hp : 2 * point ν z = internal D ν) :
    internal D μ / 2 - point μ z ≤ d := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have h1 := close_point μ ν D op hd hc hz
  have h2 : -d ≤ point μ z - point ν z :=
    (abs_le.mp (hc _ (measurableSet_singleton z))).1
  linarith only [h1, h2, hp]

include op in
theorem close_pair (hd : Measurable D.dim) {d : ℝ} (hc : Close μ ν d)
    {s t : X} (hs : s ∈ interiorSet D) (ht : t ∈ interiorSet D) (he : s ≠ t)
    (ha : 2 * point ν s = internal D ν) (hb : 2 * point ν t = internal D ν) :
    pairPrice (internal D μ) (point μ s) (point μ t) ≤ d := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hsub : ({s} : Set X) ∪ {t} ⊆ interiorSet D :=
    Set.union_subset (Set.singleton_subset_iff.mpr hs) (Set.singleton_subset_iff.mpr ht)
  have hdis : Disjoint ({s} : Set X) {t} := by simp [he]
  have hm := (measurableSet_singleton s).union (measurableSet_singleton t)
  have hh := (abs_le.mp (hc _ ((interior_measurable D hd).diff hm))).2
  rw [measureReal_diff hsub hm, measureReal_diff hsub hm,
    measureReal_union hdis (measurableSet_singleton t),
    measureReal_union hdis (measurableSet_singleton t)] at hh
  change internal D μ - (point μ s + point μ t) -
    (internal D ν - (point ν s + point ν t)) ≤ d at hh
  have hs' := close_half μ ν D op hd hc hs ha
  have ht' := close_half μ ν D op hd hc ht hb
  have hd' := close_nonneg μ ν hc
  unfold pairPrice
  rcases le_total (point μ s) (internal D μ/2) with h1 | h1 <;>
    rcases le_total (point μ t) (internal D μ/2) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    linarith only [hh, ha, hb]
  · rw [min_eq_left h1, min_eq_right h2]
    linarith only [hs']
  · rw [min_eq_right h1, min_eq_left h2]
    linarith only [ht']
  rw [min_eq_right h1, min_eq_right h2]
  linarith only [hd']

include op in
theorem close_twins (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (ht : TopPair μ D x y) {d : ℝ} (hc : Close μ ν d) (hw : twins D ν) :
    pairPrice (internal D μ) (point μ x) (point μ y) ≤ d := by
  obtain ⟨s,t, hst, ha, hb⟩ := hw
  obtain ⟨hs, ht', _⟩ := data D h hst
  have he : s ≠ t := fun e => hst (Or.inl e.le)
  exact (least_pair μ D ht hs ht' he).trans (close_pair μ ν D op hd hc hs ht' he ha hb)

include op in
theorem close_chain (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (ht : TopPair μ D x y) {d : ℝ} (hc : Close μ ν d) (hz : prob ν = 0) :
    internal D μ - point μ x ≤ d := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  obtain ⟨s, hs, hmax⟩ := maximum_point ν (show (interiorSet D).Nonempty from ⟨x, ht.first⟩)
  have hprob := crossing_lower ν D op hd h hs
    (show ∀ z ∈ interiorSet D, z ≠ s → point ν z ≤ point ν s from fun z hx _ => hmax z hx)
  have hgap : (internal D ν - point ν s)^2 ≤ 0 := by
    have hn := mul_nonneg (point_nonneg ν s) (sub_nonneg.mpr (point_le ν D hs))
    linarith only [hn, hprob, hz]
  have he := sq_eq_zero_iff.mp (le_antisymm hgap (sq_nonneg _))
  linarith only [close_point μ ν D op hd hc hs, ht.largest s hs, he]

end LinearRate.RankTwo
