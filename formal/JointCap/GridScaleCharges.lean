import JointCap.GridScalePressure
import JointCap.GridSpectrum

/-! Strict pressure for arbitrary admissible charges, including charges
that need not be constant on any prescribed system of cells. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] Y)}
  {X : Set V} {a : Family V} {R H J C n q v : ℝ}

theorem StrictCharges.strong_at (h : StrictCharges a K R n q v)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hR : ∀ x ∈ X, ‖x‖ ≤ R)
    (hn : 1 ≤ n) (hH : 0 ≤ H) (ht : ∀ i, n ≤ a.duration i ∧ a.duration i ≤ n + H)
    (hK : IsCompact K) (hv : 0 ≤ v) (L : Filter ℝ) (hl : ∀ᶠ r in L, 1 < r)
    (he : ∀ c, blockPressure a c q v < 0 → ∀ᶠ r in L, blockMoment a c r v < 1) :
    ∃ δ > 0, ∀ᶠ r in L, ∃ D > 0, Strong μ K X δ r v D := by
  have hb : CommonBlocks μ K X v L K := by
    apply compact_blocks hK
    intro P hP
    obtain ⟨c, hc, hu⟩ := h P hP
    refine ⟨exp (-n), exp_pos _, n + H, ?_⟩
    filter_upwards [he c hu] with r hr
    refine ⟨_, (blockMoment_pos hp ha.total c r v).le, hr, ?_⟩
    refine ⟨⟨a, c, ha, hp, hx, fun i => ⟨hn.trans (ht i).1, (ht i).2⟩, hc.pos, le_rfl, ?_⟩⟩
    intro F y t hf ht'
    exact charge hc hf (ht'.trans (exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right hH))))
      hR ha.contract (fun i => (ht i).1)
  obtain ⟨δ, hδ, _, hb'⟩ := hb
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hb', hl] with r hr hr'
  obtain ⟨_, hρ, hρ', hblocks⟩ := hr
  exact strong_of_blocks hblocks hX.measurableSet hμ hδ hK hr' hv hρ hρ'

variable [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {b : ℝ → Family V}

theorem StrictCharges.entropy_floor (h : StrictCharges a K R n q v)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hR : ∀ x ∈ X, ‖x‖ ≤ R)
    (hn : 1 ≤ n) (hH : 0 ≤ H) (ht : ∀ i, n ≤ a.duration i ∧ a.duration i ≤ n + H)
    (hK : IsCompact K) (hq : 1 ≤ q) (hv : 0 ≤ v) :
    ∃ δ > 0, ∃ D : ℝ, UniformEntropyFloor μ K X δ q v D := by
  rcases hq.eq_or_lt with rfl | hq'
  · let L := Filter.map (fun α : ℝ => 1 + α) (𝓝[>] 0)
    have hl : ∀ᶠ r in L, 1 < r := by
      rw [Filter.eventually_map]
      filter_upwards [self_mem_nhdsWithin] with α hα
      exact lt_add_of_pos_right _ hα
    have he (c) (hc : blockPressure a c 1 v < 0) :
        ∀ᶠ r in L, blockMoment a c r v < 1 := by
      rw [blockPressure, if_pos rfl] at hc
      rw [Filter.eventually_map]
      filter_upwards [tilt ha.total hc] with α hα
      rw [blockMoment, add_sub_cancel_left]
      exact hα
    obtain ⟨δ, hδ, hs⟩ := h.strong_at ha hp hx hX hμ hR hn hH ht hK hv L hl he
    obtain ⟨r, ⟨D, _, hd⟩, hr⟩ := (hs.and hl).exists
    exact ⟨δ, hδ, log D / (r - 1), fun _ hP _ hf => hd.shannon_entropy hX hμ hP hf hr⟩
  · have he (c) (hc : blockPressure a c q v < 0) :
        ∀ᶠ r in pure q, blockMoment a c r v < 1 := by
      rw [blockPressure, if_neg hq'.ne', div_lt_iff₀ (sub_pos.mpr hq'), zero_mul] at hc
      rw [Filter.eventually_pure]
      exact (log_neg_iff (blockMoment_pos hp ha.total c q v)).mp hc
    obtain ⟨δ, hδ, hs⟩ := h.strong_at ha hp hx hX hμ hR hn hH ht hK hv (pure q)
      (by rw [Filter.eventually_pure]; exact hq') he
    rw [Filter.eventually_pure] at hs
    obtain ⟨D, _, hd⟩ := hs
    exact ⟨δ, hδ, log D / (q - 1), fun _ hP _ hf => hd.grid_entropy hX hμ hP hf hq'⟩

theorem StoppedGrids.charge_floor (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hx : a.Preserves X)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hR : ∀ x ∈ X, ‖x‖ ≤ R)
    (hK : IsCompact K) (hn : 1 ≤ n) (hq : 1 ≤ q) (hv : 0 ≤ v)
    (h : StrictCharges (b n) K R n q v) :
    ∃ δ > 0, ∃ D : ℝ, UniformEntropyFloor μ K X δ q v D := by
  have hb := s.first n hn
  have ht := hb.duration s.duration ((neg_nonpos.mpr s.time).trans (zero_le_one.trans hn))
  exact h.entropy_floor (hb.valid ha) (hb.pos hp) (hb.preserves hx) hX hμ hR hn s.time ht hK hq hv

end JointCap
