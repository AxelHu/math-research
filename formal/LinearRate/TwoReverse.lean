import LinearRate.TwoObstruction

/-! Inverting the equality cases. On the open stratum all the internal
mass is equivalent before and after one update. At full internal mass
only the original atoms survive. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [MeasurableSpace X] [OrderTop X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

include op in
theorem complement_mass (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (hc : (x,y) ∈ crossings X) :
    (μ : Measure X).real (interiorSet D \ ({x} ∪ {y})) =
      internal D μ - (point μ x + point μ y) := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  obtain ⟨hx,hy,_⟩ := data D h hc
  have hs : ({x} : Set X) ∪ {y} ⊆ interiorSet D :=
    Set.union_subset (Set.singleton_subset_iff.mpr hx) (Set.singleton_subset_iff.mpr hy)
  have hne : x ≠ y := fun he => hc (Or.inl he.le)
  have hd' : Disjoint ({x} : Set X) {y} := by simp [hne]
  rw [measureReal_diff hs ((measurableSet_singleton x).union (measurableSet_singleton y)),
    measureReal_union hd' (measurableSet_singleton y)]
  rfl

theorem pair_step_back (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (hc : (x,y) ∈ crossings X)
    (hx : 2 * point (op.uncross μ) x = internal D (op.uncross μ))
    (hy : 2 * point (op.uncross μ) y = internal D (op.uncross μ)) :
    point μ x = point μ y ∧
      (internal D μ = 1 ∨ 2 * point μ x = internal D μ) ∧
      ∀ z ∈ interiorSet D, z ≠ x → z ≠ y → point μ z = 0 := by
  obtain ⟨hxi,hyi,_⟩ := data D h hc
  have he := (point_step_eq μ D op hd h hxi hyi).mp
    (show point (op.uncross μ) x = point (op.uncross μ) y by linarith only [hx,hy])
  refine ⟨he, ?_, ?_⟩
  · have hl := diagonal_bound D op μ hd h hc
    rw [← he] at hl
    rw [point_step μ D op hd h hxi, internal_step μ D op hd h] at hx
    have hn : 0 ≤ internal D μ - 2 * point μ x := by
      have hn : 0 ≤ (μ : Measure X).real (interiorSet D \ ({x} ∪ {y})) :=
        ENNReal.toReal_nonneg
      rw [complement_mass μ D op hd h hc] at hn
      linarith only [hn, he]
    have hz : (1-internal D μ) * (internal D μ - 2 * point μ x) = 0 := by
      apply le_antisymm _ (mul_nonneg (sub_nonneg.mpr (internal_le D μ)) hn)
      linarith only [hx,hl]
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1).symm
    exact Or.inr (sub_eq_zero.mp h2).symm
  intro z hz hzx hzy
  have hu : ({z} : Set X) ⊆ interiorSet D \ ({x} ∪ {y}) := by
    apply Set.singleton_subset_iff.mpr
    exact ⟨hz, fun he' => he'.elim hzx hzy⟩
  have hb := measureReal_mono (μ := (op.uncross μ : Measure X)) hu
  rw [complement_mass _ D op hd h hc] at hb
  apply (point_step_zero μ D op hd h hz).mp
  apply le_antisymm _ (point_nonneg _ _)
  exact hb.trans (by linarith only [hx,hy])

theorem atomic_pair_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hr : internal D μ = 1) (ht : atomicPair μ D) : twins D (op.uncross μ) := by
  obtain ⟨x,y,hc,_,he,hz⟩ := ht
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  let S := interiorSet D \ ({x} ∪ {y})
  have hs : MeasurableSet S := (interior_measurable D hd).diff
    ((measurableSet_singleton x).union (measurableSet_singleton y))
  have ho (z : X) (hu : z ∉ interiorSet D) : bit S z = 0 :=
    Set.indicator_of_notMem (show z ∉ S from fun hh => hu hh.1) _
  have hm := density μ D op hd h (bit S) (measurable_const.indicator hs)
    (bit_nonneg _) (bit_le _) ho
  have hh (z : X) : bit S z * keep μ z = 0 := by
    by_cases hzs : z ∈ S
    · have ha := hz z hzs.1 (fun hzx => hzs.2 (Or.inl hzx)) (fun hzy => hzs.2 (Or.inr hzy))
      rw [keep, degree_eq D op μ hd h hzs.1, hr, ha, sub_zero, sub_self, mul_zero]
    rw [bit, Set.indicator_of_notMem hzs, zero_mul]
  rw [bit_mass hs] at hm
  simp_rw [hh] at hm
  rw [integral_zero] at hm
  unfold S at hm
  rw [complement_mass _ D op hd h hc] at hm
  obtain ⟨hx,hy,_⟩ := data D h hc
  have hp := (point_step_eq μ D op hd h hx hy).mpr he
  exact ⟨x,y,hc,by linarith only [hm,hp],by linarith only [hm,hp]⟩

end LinearRate.RankTwo
