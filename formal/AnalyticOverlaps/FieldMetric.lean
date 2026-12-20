import AnalyticOverlaps.FieldMain

/-!
# Uniform metric bounds for an analytic embedding on a compact set

Continuity of the divided difference includes the diagonal. No
convexity of the compact set or its open neighborhood is required.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {K : Set ℂ} {f : ℂ → ℂ}

lemma dslope_continuous_pair (hf : AnalyticOnNhd ℂ f K) :
    ContinuousOn (fun p : ℂ × ℂ => dslope f p.1 p.2) (K ×ˢ K) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  apply ContinuousAt.continuousWithinAt
  have hu : Tendsto Prod.fst (𝓝 (x, y)) (𝓝 x) := continuousAt_fst
  have hv : Tendsto Prod.snd (𝓝 (x, y)) (𝓝 y) := continuousAt_snd
  by_cases he : y = x
  · subst y
    obtain ⟨U, hU, ho, hmem⟩ := _root_.mem_nhds_iff.mp (hf x hx).eventually_analyticAt
    have ha : AnalyticOnNhd ℂ f U := fun _ hz => hU hz
    change Tendsto _ _ (𝓝 (dslope f x x))
    rw [dslope_same]
    exact fixed_dslope_tendsto ha ho hmem hu hv
  have hn : y - x ≠ 0 := sub_ne_zero.mpr he
  have h₁ := (hf x hx).continuousAt.tendsto.comp hu
  have h₂ := (hf y hy).continuousAt.tendsto.comp hv
  change Tendsto _ _ (𝓝 (dslope f x y))
  rw [dslope_of_ne _ he, slope_def_field]
  apply ((h₂.sub h₁).div (hv.sub hu) hn).congr'
  filter_upwards [(hv.sub hu).eventually (isOpen_ne.mem_nhds hn)] with p hp
  rw [dslope_of_ne _ (sub_ne_zero.mp hp), slope_def_field]
  rfl

lemma nonzero_pair (hi : InjOn f K) (hd : ∀ z ∈ K, deriv f z ≠ 0)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) : dslope f x y ≠ 0 := by
  by_cases he : y = x
  · subst y
    rw [dslope_same]
    exact hd x hx
  rw [dslope_of_ne _ he, slope_def_field]
  exact div_ne_zero (sub_ne_zero.mpr (fun h => he (hi hy hx h))) (sub_ne_zero.mpr he)

lemma norm_dslope_pair (f : ℂ → ℂ) (x y : ℂ) :
    ‖f y - f x‖ = ‖dslope f x y‖ * ‖y - x‖ := by
  rw [← sub_smul_dslope f x y, norm_smul, mul_comm]

theorem compact_lower (hc : IsCompact K) (hne : K.Nonempty)
    (hf : AnalyticOnNhd ℂ f K) (hi : InjOn f K) (hd : ∀ z ∈ K, deriv f z ≠ 0) :
    ∃ κ > 0, LowerOn K f κ := by
  let g (p : ℂ × ℂ) := ‖dslope f p.1 p.2‖
  have hg : ContinuousOn g (K ×ˢ K) := (dslope_continuous_pair hf).norm
  obtain ⟨p, hp, hmin⟩ := (hc.prod hc).exists_isMinOn (hne.prod hne) hg
  have hpos : 0 < g p := norm_pos_iff.mpr (nonzero_pair hi hd hp.1 hp.2)
  refine ⟨g p, hpos, ?_⟩
  intro z hz u hu
  have hb : g p ≤ g (u, z) := hmin (show (u, z) ∈ K ×ˢ K from ⟨hu, hz⟩)
  rw [norm_dslope_pair f u z]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem compact_upper (hc : IsCompact K) (hf : AnalyticOnNhd ℂ f K) :
    ∃ C > 0, ∀ x ∈ K, ∀ y ∈ K, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨C, hC⟩ := (hc.prod hc).exists_bound_of_continuousOn (dslope_continuous_pair hf)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx y hy
  have hb : ‖dslope f x y‖ ≤ C := hC (x, y) ⟨hx, hy⟩
  rw [norm_dslope_pair f x y]
  exact mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) (norm_nonneg _)

end AnalyticOverlaps.Field
