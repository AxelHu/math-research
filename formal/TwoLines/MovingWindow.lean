import TwoLines.Scenery

/-!
# Continuity of normalized sceneries

At radii with no mass on the boundary, moving the window gives weak
convergence by dominated convergence, including the normalizing factor.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {x : ℂ} {r : ℝ}

theorem integral_rawScene (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ)
    (g : BoundedContinuousFunction ℂ ℝ) (r : ℝ) :
    (∫ y, g y ∂(rawScene μ x r : Measure ℂ)) =
    ∫ y, (window x r).indicator (fun z => g (blow x r z)) y ∂μ := by
  rw [integral_indicator (window_closed _ _).measurableSet]
  exact integral_map (blow_continuous _ _).measurable.aemeasurable
    g.continuous.measurable.aestronglyMeasurable

theorem moving_indicator_limit (g : BoundedContinuousFunction ℂ ℝ)
    (hr : 0 < r) {l : Filter ℝ} (hl : l ≤ 𝓝 r) {z : ℂ}
    (hz : maxDist x z ≠ r ∨ ∀ᶠ a in l, r ≤ a) :
    Tendsto (fun a => (window x a).indicator (fun y => g (blow x a y)) z)
      l (𝓝 ((window x r).indicator (fun y => g (blow x r y)) z)) := by
  rcases le_or_gt (maxDist x z) r with h | h
  · rw [indicator_of_mem (show z ∈ window x r from h)]
    have hb : ContinuousAt (fun a => blow x a z) r := by
      unfold blow
      exact continuousAt_const.div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr hr.ne')
    apply ((g.continuous.continuousAt.comp hb).tendsto.mono_left hl).congr'
    have hw : ∀ᶠ a in l, z ∈ window x a := by
      rcases hz with hn | he
      · exact ((eventually_gt_nhds (h.lt_of_ne hn)).filter_mono hl).mono fun _ ha => ha.le
      · exact he.mono fun _ ha => h.trans ha
    exact hw.mono fun a ha => (indicator_of_mem ha (fun y => g (blow x a y))).symm
  · rw [indicator_of_notMem (show z ∉ window x r from not_le.mpr h)]
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_lt_nhds h).filter_mono hl] with a ha
    exact (indicator_of_notMem (show z ∉ window x a from not_le.mpr ha)
      (fun y => g (blow x a y))).symm

theorem rawScene_tendsto (hr : 0 < r) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : l ≤ 𝓝 r) (hs : ∀ᵐ z ∂μ, maxDist x z ≠ r ∨ ∀ᶠ a in l, r ≤ a) :
    Tendsto (rawScene μ x) l (𝓝 (rawScene μ x r)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp_rw [integral_rawScene]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
  · exact Eventually.of_forall fun a =>
      ((g.continuous.comp (blow_continuous _ _)).measurable.indicator
        (window_closed _ _).measurableSet).aestronglyMeasurable
  · refine Eventually.of_forall fun a => ae_of_all μ fun z => ?_
    by_cases h : z ∈ window x a
    · rw [indicator_of_mem h]
      exact g.norm_coe_le_norm _
    · rw [indicator_of_notMem h, norm_zero]
      exact norm_nonneg _
  · exact integrable_const _
  · exact hs.mono fun _ hz => moving_indicator_limit g hr hl hz

theorem rawScene_continuousAt (hr : 0 < r) (hs : ∀ᵐ z ∂μ, maxDist x z ≠ r) :
    ContinuousAt (rawScene μ x) r :=
  rawScene_tendsto hr le_rfl (hs.mono fun _ h => Or.inl h)

theorem rawScene_right (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ) (hr : 0 < r) :
    Tendsto (rawScene μ x) (𝓝[≥] r) (𝓝 (rawScene μ x r)) :=
  rawScene_tendsto hr nhdsWithin_le_nhds
    (ae_of_all _ fun _ => Or.inr self_mem_nhdsWithin)

theorem scenery_continuous (hx : x ∈ μ.support)
    (hb : ∀ r : ℝ, 0 < r → ∀ᵐ z ∂μ, maxDist x z ≠ r) :
    Continuous (scenery μ x) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hr := dyadicRadius_pos t
  exact FiniteMeasure.tendsto_normalize_of_tendsto
    ((rawScene_continuousAt hr (hb _ hr)).tendsto.comp
      dyadicRadius_continuous.continuousAt.tendsto) (rawScene_ne_zero hx hr)

end
end TwoLines
