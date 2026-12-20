import LinearRate.Interior

/-! Rank two without any cardinality assumption. A crossing pair consists
of distinct internal points. Its two diagonal atoms and the crossing
event are disjoint parts of the product of the internal laws. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] (D : Dimension X)

theorem data (h : D.dim ⊤ = 2) {x y : X} (hc : (x,y) ∈ crossings X) :
    x ∈ interiorSet D ∧ y ∈ interiorSet D ∧
      x ⊓ y ∉ interiorSet D ∧ x ⊔ y ∉ interiorSet D := by
  have ha := D.strict (lt_of_le_of_ne (inf_le_left : x ⊓ y ≤ x)
    (fun he => hc (Or.inl (inf_eq_left.mp he))))
  have hb := D.strict (lt_of_le_of_ne (inf_le_right : x ⊓ y ≤ y)
    (fun he => hc (Or.inr (inf_eq_right.mp he))))
  have hu := dim_lt_top_succ D (x ⊔ y)
  have hm := D.modular x y
  simp only [interiorSet, Set.mem_setOf_eq]
  omega

theorem internal_neighbors (h : D.dim ⊤ = 2) {x : X} (hx : x ∈ interiorSet D) :
    neighbors Set.univ x = interiorSet D \ {x} := by
  ext y
  constructor
  · intro hy
    exact ⟨(data D h hy.2).2.1, fun he => hy.2 (Or.inr (show y = x from he).le)⟩
  rintro ⟨hy, he⟩
  refine ⟨Set.mem_univ _, ?_⟩
  intro hxy
  apply he
  have heq : D.dim x = D.dim y := by
    simp only [interiorSet, Set.mem_setOf_eq] at hx hy
    omega
  exact (D.eq_of_comparable hxy heq).symm

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

def point (x : X) : ℝ := (μ : Measure X).real {x}

def prob : ℝ := (pairLaw μ).real (crossings X)

def twins : Prop :=
  ∃ x y : X, (x,y) ∈ crossings X ∧
    2 * point μ x = internal D μ ∧ 2 * point μ y = internal D μ

def keep (x : X) : ℝ := 1 - degree μ Set.univ x

omit [Lattice X] [OrderTop X] in
theorem point_nonneg (x : X) : 0 ≤ point μ x := ENNReal.toReal_nonneg

omit [OrderTop X] in
theorem prob_nonneg : 0 ≤ prob μ := ENNReal.toReal_nonneg

omit [OrderTop X] in
theorem prob_le : prob μ ≤ 1 :=
  (measureReal_mono (μ := pairLaw μ) (Set.subset_univ _)).trans_eq probReal_univ

theorem internal_le : internal D μ ≤ 1 :=
  (measureReal_mono (μ := (μ : Measure X)) (Set.subset_univ _)).trans_eq probReal_univ

omit [OrderTop X] in
theorem degree_le (x : X) : degree μ Set.univ x ≤ 1 :=
  (measureReal_mono (μ := (μ : Measure X)) (Set.subset_univ _)).trans_eq probReal_univ

omit [OrderTop X] in
theorem keep_nonneg (x : X) : 0 ≤ keep μ x := sub_nonneg.mpr (degree_le μ x)

omit [OrderTop X] in
theorem keep_le (x : X) : keep μ x ≤ 1 := sub_le_self _ (degree_nonneg μ x)

omit [OrderTop X] in
theorem keep_measurable (hm : MeasurableSet (crossings X)) : Measurable (keep μ) :=
  measurable_const.sub (degree_measurable μ hm MeasurableSet.univ)

include op in
theorem degree_eq (hd : Measurable D.dim) (h : D.dim ⊤ = 2) {x : X}
    (hx : x ∈ interiorSet D) : degree μ Set.univ x = internal D μ - point μ x := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  unfold degree internal point
  rw [internal_neighbors D h hx, measureReal_diff (Set.singleton_subset_iff.mpr hx)
    (measurableSet_singleton x)]

theorem degree_zero (h : D.dim ⊤ = 2) {x : X} (hx : x ∉ interiorSet D) :
    degree μ Set.univ x = 0 := by
  have he : neighbors Set.univ x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hy => hx (data D h hy.2).1
  rw [degree, he, measureReal_empty]

include op in
theorem diagonal_bound (hd : Measurable D.dim) (h : D.dim ⊤ = 2) {x y : X}
    (hc : (x,y) ∈ crossings X) :
    prob μ + point μ x ^ 2 + point μ y ^ 2 ≤ internal D μ ^ 2 := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  let A := ({x} ×ˢ {x} : Set (X × X))
  let B := ({y} ×ˢ {y} : Set (X × X))
  have h1 : Disjoint (crossings X) A := by
    apply Set.disjoint_left.mpr
    rintro ⟨s,t⟩ hs ⟨hs',ht'⟩
    exact hs (Or.inl (((show s = x from hs').trans (show t = x from ht').symm).le))
  have h2 : Disjoint (crossings X ∪ A) B := by
    apply Set.disjoint_left.mpr
    rintro ⟨s,t⟩ (hs | hs) ⟨hs',ht'⟩
    · exact hs (Or.inl (((show s = y from hs').trans (show t = y from ht').symm).le))
    exact hc (Or.inl (((show s = x from hs.1).symm.trans (show s = y from hs')).le))
  have hsub : (crossings X ∪ A) ∪ B ⊆ interiorSet D ×ˢ interiorSet D := by
    have hx := (data D h hc).1
    have hy := (data D h hc).2.1
    rintro ⟨s,t⟩ ((hz | hz) | hz)
    · exact ⟨(data D h hz).1, (data D h hz).2.1⟩
    · exact ⟨(show s = x from hz.1).symm ▸ hx, (show t = x from hz.2).symm ▸ hx⟩
    exact ⟨(show s = y from hz.1).symm ▸ hy, (show t = y from hz.2).symm ▸ hy⟩
  have hh := measureReal_mono (μ := pairLaw μ) hsub
  rw [measureReal_union h2 ((measurableSet_singleton y).prod (measurableSet_singleton y)),
    measureReal_union h1 ((measurableSet_singleton x).prod (measurableSet_singleton x))] at hh
  unfold A B pairLaw at hh
  rw [measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod] at hh
  simp only [sq]
  exact hh

omit [OrderTop X] in
theorem pair_lower (hm : MeasurableSet (crossings X)) (hd : Measurable D.dim) {x y : X}
    (hc : (x,y) ∈ crossings X) :
    2 * point μ x * point μ y ≤ prob μ := by
  haveI := D.measurable_singletons hm hd
  have hs : ({x} ×ˢ {y} : Set (X × X)) ∪ ({y} ×ˢ {x}) ⊆ crossings X := by
    rintro ⟨s,t⟩ (hz | hz)
    · have he : (s,t) = (x,y) := Prod.ext hz.1 hz.2
      rw [he]
      exact hc
    have he : (s,t) = (y,x) := Prod.ext hz.1 hz.2
    rw [he]
    exact fun he' => hc he'.symm
  have hd' : Disjoint ({x} ×ˢ {y} : Set (X × X)) ({y} ×ˢ {x}) := by
    apply Set.disjoint_left.mpr
    intro z hl hr
    exact hc (Or.inl (((show z.1 = x from hl.1).symm.trans (show z.1 = y from hr.1)).le))
  have hh := measureReal_mono (μ := pairLaw μ) hs
  rw [measureReal_union hd' ((measurableSet_singleton y).prod (measurableSet_singleton x)),
    pairLaw, measureReal_prod_prod, measureReal_prod_prod] at hh
  unfold point prob pairLaw
  linarith only [hh]

theorem prob_internal (h : D.dim ⊤ = 2) : prob μ ≤ internal D μ ^ 2 := by
  have hs : crossings X ⊆ interiorSet D ×ˢ interiorSet D := by
    rintro ⟨x,y⟩ hz
    exact ⟨(data D h hz).1, (data D h hz).2.1⟩
  have hh := measureReal_mono (μ := pairLaw μ) hs
  rw [pairLaw, measureReal_prod_prod, ← sq] at hh
  exact hh

end LinearRate.RankTwo
