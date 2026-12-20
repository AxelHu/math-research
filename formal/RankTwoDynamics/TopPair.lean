import LinearRate.TwoVariation
import ChainDynamics.Best

/-! The largest two internal masses exist on an arbitrary measurable
rank-two lattice whenever the crossing probability is positive.
Missing positive masses are represented by points of zero mass. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)

theorem maximum_point [MeasurableSingletonClass X] {S : Set X} (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, point μ y ≤ point μ x := by
  classical
  by_cases hp : ∃ z ∈ S, 0 < point μ z
  · obtain ⟨z, hz, hpos⟩ := hp
    let A := {x | x ∈ S ∧ point μ z ≤ point μ x}
    have hfin : A.Finite := (finite_heavy μ hpos).subset fun _ hx => hx.2
    have hz' : z ∈ A := ⟨hz, le_rfl⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image hfin.toFinset (point μ)
      ⟨z, hfin.mem_toFinset.mpr hz'⟩
    have hx' := hfin.mem_toFinset.mp hx
    refine ⟨x, hx'.1, fun y hy => ?_⟩
    rcases le_total (point μ y) (point μ z) with h | h
    · exact h.trans hx'.2
    exact hmax y (hfin.mem_toFinset.mpr ⟨hy, h⟩)
  obtain ⟨z, hz⟩ := hs
  exact ⟨z, hz, fun y hy => (le_of_not_gt fun h => hp ⟨y, hy, h⟩).trans (point_nonneg μ z)⟩

variable [Lattice X] [OrderTop X] (D : Dimension X) (op : Operations X)

structure TopPair (x y : X) : Prop where
  first : x ∈ interiorSet D
  second : y ∈ interiorSet D
  ne : x ≠ y
  largest : ∀ z ∈ interiorSet D, point μ z ≤ point μ x
  next : ∀ z ∈ interiorSet D, z ≠ x → point μ z ≤ point μ y

include op in
theorem top_pair (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (hp : 0 < prob μ) :
    ∃ x y : X, TopPair μ D x y := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hc : (crossings X).Nonempty := by
    by_contra hh
    rw [prob, Set.not_nonempty_iff_eq_empty.mp hh, measureReal_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨⟨s,t⟩, hst⟩ := hc
  obtain ⟨hs, ht, _⟩ := data D h hst
  obtain ⟨x, hx, hl⟩ := maximum_point μ (show (interiorSet D).Nonempty from ⟨s, hs⟩)
  have hne : (interiorSet D \ {x}).Nonempty := by
    by_cases he : t = x
    · exact ⟨s, hs, fun hz => hst (Or.inl (((show s = x from hz).trans he.symm).le))⟩
    exact ⟨t, ht, he⟩
  obtain ⟨y, hy, hn⟩ := maximum_point μ hne
  exact ⟨x, y, hx, hy.1, fun he => hy.2 he.symm, hl, fun z hz hzx => hn z ⟨hz, hzx⟩⟩

include op in
theorem point_pair_le (hd : Measurable D.dim)
    {x y : X} (hx : x ∈ interiorSet D) (hy : y ∈ interiorSet D) (hne : x ≠ y) :
    point μ x + point μ y ≤ internal D μ := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hsub : ({x} : Set X) ∪ {y} ⊆ interiorSet D :=
    Set.union_subset (Set.singleton_subset_iff.mpr hx) (Set.singleton_subset_iff.mpr hy)
  have hd' : Disjoint ({x} : Set X) {y} := by simp [hne]
  have hh := measureReal_mono (μ := (μ : Measure X)) hsub
  rw [measureReal_union hd' (measurableSet_singleton y)] at hh
  exact hh

def pairPrice (r a b : ℝ) := r - min a (r/2) - min b (r/2)

def chainOrPair (r a b : ℝ) := min (r - a) (pairPrice r a b)

theorem pairPrice_nonneg (r a b : ℝ) : 0 ≤ pairPrice r a b := by
  unfold pairPrice
  linarith only [min_le_right a (r/2), min_le_right b (r/2)]

theorem pairPrice_symm (r a b : ℝ) : pairPrice r a b = pairPrice r b a := by
  unfold pairPrice
  ring

theorem pairPrice_mono {r a b u v : ℝ} (ha : u ≤ a) (hb : v ≤ b) :
    pairPrice r a b ≤ pairPrice r u v :=
  sub_le_sub (sub_le_sub_left (min_le_min_right _ ha) _) (min_le_min_right _ hb)

theorem least_pair {x y : X} (hp : TopPair μ D x y)
    {s t : X} (hs : s ∈ interiorSet D) (ht : t ∈ interiorSet D) (hne : s ≠ t) :
    pairPrice (internal D μ) (point μ x) (point μ y) ≤
      pairPrice (internal D μ) (point μ s) (point μ t) := by
  by_cases he : t = x
  · rw [pairPrice_symm _ (point μ s)]
    exact pairPrice_mono (hp.largest t ht) (hp.next s hs (fun h => hne (h.trans he.symm)))
  exact pairPrice_mono (hp.largest s hs) (hp.next t ht he)

end LinearRate.RankTwo
