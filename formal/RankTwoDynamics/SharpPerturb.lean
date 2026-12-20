import RankTwoDynamics.PairPerturb

/-! Joint sharpness on any rank-two lattice admitting a crossing.
Already after one step the sharp constants are approached as the
amount transferred to the second point tends to zero. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (D : Dimension X) (op : Operations X)

theorem sharp_perturbation (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (hc : (x,y) ∈ crossings X) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    ∃ μ ν α β : ProbabilityMeasure X, ∃ s t : Finset X,
      ChainLimit op μ α s ∧ ChainLimit op ν β t ∧ tv μ ν = u ∧
      op.remaining μ 0 = 0 ∧ op.remaining ν 0 = 2*u ∧
      tv α β = 2*u ∧ interiorVariation D α β = 2*u ∧
      ∀ n : ℕ, interiorVariation D (op.iterate μ n) (op.iterate ν n) = 2*u ∧
        2*u-u^2 ≤ tv (op.iterate μ (n+1)) (op.iterate ν (n+1)) ∧
        op.remaining μ (n+1) = 0 ∧ op.remaining ν (n+1) ≤ 2*u^2 := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hx := (data D h hc).1
  have hy := (data D h hc).2.1
  obtain ⟨μ,ν,hi,ha,hb,hj,hc',he,hv⟩ := pair_perturbation D op hd h hc hu hu'
  obtain ⟨α,s,hα,_⟩ := D.variation_limit op μ hd
  obtain ⟨β,t,hβ,_⟩ := D.variation_limit op ν hd
  have hs : internal D μ = point μ x + point μ y := by rw [hi,ha,hb,add_zero]
  have ht : internal D ν = point ν x + point ν y := by rw [hj,hc',he]; ring
  have hμ := pair_tail μ D op hd h hc hs (by linarith only [ha,hb])
  have hν := pair_tail ν D op hd h hc ht (by linarith only [hc',he,hu'])
  have h₁ : op.remaining μ 0 = 0 := by rw [hμ, op.iterate_zero, hb, mul_zero]
  have h₂ : op.remaining ν 0 = 2*u := by rw [hν, op.iterate_zero, he]
  have hm := internal_limit op μ D hd h hα 0
  have hn := internal_limit op ν D hd h hβ 0
  rw [op.iterate_zero,hi,h₁] at hm
  rw [op.iterate_zero,hj,h₂] at hn
  have ho : interiorVariation D μ ν ≤ 2*u := (variation_le_tv D μ ν).trans_eq (by rw [hv])
  refine ⟨μ,ν,α,β,s,t,hα,hβ,hv,h₁,h₂,le_antisymm ?_ ?_,le_antisymm ?_ ?_,?_⟩
  · exact (rank_two_tv_limit D op μ ν h hα hβ).trans_eq (by rw [hv])
  · have hh := (le_abs_self _).trans (event_le_tv α β (interior_measurable D hd))
    change internal D α - internal D β ≤ _ at hh
    linarith only [hh,hm,hn]
  · exact (internal_nonexpansive_limit D op μ ν h hα hβ).trans ho
  · have hh := (le_abs_self _).trans (loss_from_bound D α β hd (variation_bound D α β))
    linarith only [hh,hm,hn]
  intro n
  refine ⟨le_antisymm ((internal_nonexpansive D op μ ν h n).trans ho) ?_,?_,?_,?_⟩
  · have hh := two_point_contrast (op.iterate μ n) (op.iterate ν n) D op hd hx hy
    rw [(pair_orbit μ D op hd h hc hs n).2, (pair_orbit ν D op hd h hc ht n).2] at hh
    linarith only [hh,ha,hb,hc',he]
  · have hu₁ := (pair_orbit μ D op hd h hc hs (n+1)).2
    have hu₂ := point_antitone ν D op hd h hx (show 0+1 ≤ n+1 by omega)
    dsimp only at hu₂
    rw [op.iterate_succ ν 0,op.iterate_zero,point_step _ D op hd h hx,hj,hc'] at hu₂
    have hh := (le_abs_self _).trans
      (event_le_tv (op.iterate μ (n+1)) (op.iterate ν (n+1)) (measurableSet_singleton x))
    change point (op.iterate μ (n+1)) x - point (op.iterate ν (n+1)) x ≤ _ at hh
    linarith only [hh,hu₁,hu₂,ha,hb,point_nonneg (op.iterate μ (n+1)) y]
  · rw [hμ]
    have hu₁ := point_antitone μ D op hd h hy (Nat.zero_le (n+1))
    dsimp only at hu₁
    rw [op.iterate_zero,hb] at hu₁
    linarith only [hu₁,point_nonneg (op.iterate μ (n+1)) y]
  rw [hν]
  have hu₂ := point_antitone ν D op hd h hy (show 0+1 ≤ n+1 by omega)
  dsimp only at hu₂
  rw [op.iterate_succ ν 0,op.iterate_zero,point_step _ D op hd h hy,hj,he] at hu₂
  linarith only [hu₂]

end LinearRate.RankTwo
