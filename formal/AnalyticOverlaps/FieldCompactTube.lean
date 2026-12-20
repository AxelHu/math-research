import AnalyticOverlaps.FieldRealBranch

/-!
# Injective holomorphic extension around a compact set

The pair of endpoints varies in the product metric. The diagonal
is included in the nonvanishing condition on the divided difference.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {I : Set ℂ} {F : ℂ → ℂ}

theorem compact_injective_tube (hc : IsCompact I) (ha : AnalyticOnNhd ℂ F I)
    (hi : InjOn F I) (hd : ∀ z ∈ I, deriv F z ≠ 0) :
    ∃ δ > 0, ∀ s : ℝ, s ≤ δ →
      InjOn F (thickening s I) ∧ ∀ z ∈ thickening s I, deriv F z ≠ 0 := by
  let U := {z | AnalyticAt ℂ F z}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h => AnalyticAt.eventually_analyticAt h
  have hI : I ⊆ U := fun z hz => ha z hz
  let V := {p : ℂ × ℂ | dslope F p.1 p.2 ≠ 0}
  have hv : I ×ˢ I ⊆ interior V := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have ha' : AnalyticOnNhd ℂ F U := fun _ hz => hz
    have hs := (dslope_continuous_pair ha').continuousAt
      ((hu.prod hu).mem_nhds (show (x,y) ∈ U ×ˢ U from ⟨hI hx, hI hy⟩))
    exact mem_interior_iff_mem_nhds.mpr
      (hs.eventually (isOpen_ne.mem_nhds (nonzero_pair hi hd hx hy)))
  obtain ⟨δ, hδ, hsub⟩ := (hc.prod hc).exists_thickening_subset_open isOpen_interior hv
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  have hpair (x : ℂ) (hx : x ∈ thickening s I) (y : ℂ) (hy : y ∈ thickening s I) :
      dslope F x y ≠ 0 := by
    obtain ⟨a, ha, hxa⟩ := mem_thickening_iff.mp hx
    obtain ⟨b, hb, hyb⟩ := mem_thickening_iff.mp hy
    have hm : (x, y) ∈ thickening δ (I ×ˢ I) :=
      mem_thickening_iff.mpr ⟨(a, b), ⟨ha, hb⟩, by
        rw [Prod.dist_eq]
        exact max_lt (hxa.trans_le hs) (hyb.trans_le hs)⟩
    exact interior_subset (hsub hm)
  constructor
  · intro x hx y hy he
    have heq := sub_smul_dslope F y x
    rw [smul_eq_mul, he, sub_self] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (hpair y hy x hx))
  · intro z hz
    simpa only [dslope_same] using hpair z hz z hz

theorem compact_upper_tube (hc : IsCompact I) (hne : I.Nonempty)
    (ha : AnalyticOnNhd ℂ F I) (hb : ∀ z ∈ I, ‖deriv F z‖ < 1) :
    ∃ δ > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      AnalyticOnNhd ℂ F (thickening δ I) ∧ ∀ z ∈ thickening δ I, ‖deriv F z‖ ≤ ρ := by
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne ha.deriv.continuousOn.norm
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (hb p hp)
  let U := {z | AnalyticAt ℂ F z ∧ ‖deriv F z‖ < ρ}
  have hI : I ⊆ interior U := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    have hlt : ‖deriv F z‖ < ρ := (hmax hz).trans_lt hρ
    exact (ha z hz).eventually_analyticAt.and
      ((ha z hz).deriv.continuousAt.norm.eventually (gt_mem_nhds hlt))
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open isOpen_interior hI
  exact ⟨δ, hδ, ρ, (norm_nonneg _).trans_lt hρ, hρ',
    fun _ hz => (interior_subset (hsub hz)).1, fun _ hz => (interior_subset (hsub hz)).2.le⟩

end AnalyticOverlaps.Field
