import LinearRate.TwoInfinite

/-! Suprema at the initial time. Finite internal sets give maxima,
while infinite sets always allow simultaneous approximation. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

theorem initial_tail (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {ν : ProbabilityMeasure X} {s : Finset X} (hν : ChainLimit op μ ν s) :
    op.remaining μ 0 ≤ 1 ∧
    (op.remaining μ 0 = 1 ↔ internal D μ = 1 ∧ internal D ν = 0) := by
  have he := internal_limit op μ D hd h hν 0
  rw [op.iterate_zero] at he
  have hl := internal_nonneg D ν
  have hu := internal_le D μ
  rw [← he]
  refine ⟨(sub_le_self _ hl).trans hu, ?_, ?_⟩
  · intro hh
    constructor <;> linarith only [hl,hu,hh]
  rintro ⟨ha,hb⟩
  rw [ha,hb,sub_zero]

theorem tail_maximum (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hc : (crossings X).Nonempty) :
    IsGreatest (Set.range (fun ν : ProbabilityMeasure X => op.remaining ν 0)) 1 := by
  obtain ⟨ν,hν⟩ := full_pair_exists D op hd hc
  obtain ⟨hr,he⟩ := (full_pair_iff ν D op hd h).mp hν
  refine ⟨⟨ν,?_⟩,?_⟩
  · exact ((sharp_time_equality ν D op hd h 0).2.mpr he).trans hr
  rintro _ ⟨ξ,rfl⟩
  exact (tail_internal op ξ D hd h 0).trans (internal_le D _)

theorem finite_initial_maxima (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {S : Finset X} (hs : (S : Set X) = interiorSet D) (hm : 2 ≤ S.card) :
    IsGreatest (Set.range (prob : ProbabilityMeasure X → ℝ)) (flatRatio S.card) ∧
    ∀ k : ℕ, 1 ≤ k → IsGreatest
      (Set.range (fun ν : ProbabilityMeasure X => tv ν (op.iterate ν k)))
      (1 - leastMass (flatRatio S.card) k) := by
  obtain ⟨ν,hν,hu⟩ := flat_exists D op hd hs.subset (by omega)
  refine ⟨⟨⟨ν,(initial_crossing ν D op hd h hν hm).2.mpr hu⟩, ?_⟩, fun k hk => ?_⟩
  · rintro _ ⟨ξ,rfl⟩
    exact (initial_crossing ξ D op hd h (entire_support ξ D op hd hs) hm).1
  refine ⟨⟨ν,(initial_window ν D op hd h hν hm hk).2.mpr hu⟩,?_⟩
  rintro _ ⟨ξ,rfl⟩
  exact (initial_window ξ D op hd h (entire_support ξ D op hd hs) hm hk).1

theorem infinite_initial_suprema (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hi : (interiorSet D).Infinite) :
    IsLUB (Set.range (prob : ProbabilityMeasure X → ℝ)) 1 ∧
    ∀ k : ℕ, 1 ≤ k → IsLUB
      (Set.range (fun ν : ProbabilityMeasure X => tv ν (op.iterate ν k))) 1 := by
  refine ⟨⟨?_,?_⟩,fun k hk => ⟨?_,?_⟩⟩
  · rintro _ ⟨ξ,rfl⟩
    exact prob_le ξ
  · intro r hr
    apply le_of_not_gt
    intro hh
    obtain ⟨ν,hν,_⟩ := infinite_approximation D op hd h hi hh
    exact hν.not_ge (hr ⟨ν,rfl⟩)
  · rintro _ ⟨ξ,rfl⟩
    exact (initial_interval_bounds ξ D op hd h hk).2
  intro r hr
  apply le_of_not_gt
  intro hh
  obtain ⟨ν,_,hv⟩ := infinite_approximation D op hd h hi hh
  exact (hv k hk).not_ge (hr ⟨ν,rfl⟩)

end LinearRate.RankTwo
