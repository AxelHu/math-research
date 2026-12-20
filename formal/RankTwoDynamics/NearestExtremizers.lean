import RankTwoDynamics.CloseLower

/-! The distances are attained, including when the original law has
a diffuse internal restriction. We characterize the least tolerances
for event-wise probability discrepancies. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

def costs (P : ProbabilityMeasure X → Prop) : Set ℝ :=
  {d | ∃ ν : ProbabilityMeasure X, P ν ∧ Close μ ν d}

theorem top_crossing (h : D.dim ⊤ = 2) {x y : X} (ht : TopPair μ D x y) :
    (x,y) ∈ crossings X := by
  have hh : y ∈ neighbors Set.univ x := by
    rw [internal_neighbors D h ht.first]
    exact ⟨ht.second, ht.ne.symm⟩
  exact hh.2

include op in
theorem nearest_chain (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (ht : TopPair μ D x y) :
    IsLeast (costs μ (fun ν => prob ν = 0)) (internal D μ - point μ x) := by
  have hp := internal_nonneg D μ
  obtain ⟨ν, hv⟩ := replace_exists μ D hd x y hp (le_refl (0:ℝ)) (add_zero _)
  obtain ⟨ha, hb⟩ := replace_points μ ν D op hd ht.first ht.second ht.ne hv
  have hr := replace_internal μ ν D hd ht.first ht.second hv
  have hn := sub_nonneg.mpr (point_le μ D ht.first)
  have hz : prob ν = 0 := by
    have hh := diagonal_bound D op ν hd h (top_crossing μ D h ht)
    rw [ha, hb, hr] at hh
    linarith only [hh, prob_nonneg ν]
  refine ⟨⟨ν, hz, replace_close μ ν D op hd ht.first ht.second ht.ne hv hn le_rfl ?_ ?_⟩, ?_⟩
  · linarith only [hn, point_nonneg μ y]
  · linarith only [point_nonneg μ y]
  rintro d ⟨ξ, he, hc⟩
  exact close_chain μ ξ D op hd h ht hc he

include op in
theorem nearest_twins (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (ht : TopPair μ D x y) :
    IsLeast (costs μ (twins D)) (pairPrice (internal D μ) (point μ x) (point μ y)) := by
  have ha : 0 ≤ internal D μ / 2 := div_nonneg (internal_nonneg D μ) (by norm_num)
  obtain ⟨ν, hv⟩ := replace_exists μ D hd x y ha ha (add_halves _)
  obtain ⟨hx, hy⟩ := replace_points μ ν D op hd ht.first ht.second ht.ne hv
  have hr := replace_internal μ ν D hd ht.first ht.second hv
  have hw : twins D ν := by
    refine ⟨x, y, top_crossing μ D h ht, ?_, ?_⟩ <;> linarith only [hx, hy, hr]
  refine ⟨⟨ν, hw, replace_close μ ν D op hd ht.first ht.second ht.ne hv
    (pairPrice_nonneg _ _ _) ?_ ?_ ?_⟩, ?_⟩
  · unfold pairPrice
    linarith only [min_le_left (point μ x) (internal D μ/2),
      min_le_right (point μ y) (internal D μ/2)]
  · unfold pairPrice
    linarith only [min_le_right (point μ x) (internal D μ/2),
      min_le_left (point μ y) (internal D μ/2)]
  · unfold pairPrice
    linarith only [min_le_left (point μ x) (internal D μ/2),
      min_le_left (point μ y) (internal D μ/2)]
  rintro d ⟨ξ, he, hc⟩
  exact close_twins μ ξ D op hd h ht hc he

include op in
theorem nearest_equality (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (ht : TopPair μ D x y) :
    IsLeast (costs μ (fun ν => prob ν = 0 ∨ twins D ν))
      (chainOrPair (internal D μ) (point μ x) (point μ y)) := by
  have hu := nearest_chain μ D op hd h ht
  have hv := nearest_twins μ D op hd h ht
  unfold chainOrPair
  constructor
  · rcases le_total (internal D μ - point μ x)
        (pairPrice (internal D μ) (point μ x) (point μ y)) with hle | hle
    · rw [min_eq_left hle]
      obtain ⟨ν, hz, hc⟩ := hu.1
      exact ⟨ν, Or.inl hz, hc⟩
    rw [min_eq_right hle]
    obtain ⟨ν, hz, hc⟩ := hv.1
    exact ⟨ν, Or.inr hz, hc⟩
  rintro d ⟨ξ, he | he, hc⟩
  · exact (min_le_left _ _).trans (hu.2 ⟨ξ, he, hc⟩)
  exact (min_le_right _ _).trans (hv.2 ⟨ξ, he, hc⟩)

end LinearRate.RankTwo
