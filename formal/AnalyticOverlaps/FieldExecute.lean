import AnalyticOverlaps.FieldProgram

/-!
# Lifting a trajectory approximation inside an invariant subdomain
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω L D J K : Set ℂ}
variable {f : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {T ε t : ℝ}

theorem Available.execute (hf : Available Ω φ f) (ho : IsOpen Ω)
    (hc : IsCompact K) (hk : K ⊆ D) (hp : Paths f J K T X)
    (hd : IsOpen D) (hdL : D ⊆ L) (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hi : ∀ i, InjOn (φ i) Ω)
    (hm : ∀ i, MapsTo (φ i) D D) (i : ι) (he : 0 < ε) :
    Executable Ω φ D L J T X ε := by
  obtain ⟨r, hr, hs⟩ := hc.exists_cthickening_subset_open hd hk
  have hdΩ := hdL.trans hLΩ
  have hφ' (j : ι) : Branch D (φ j) :=
    ⟨(hφ j).analytic.mono hdΩ, hm j, fun _ hz => (hφ j).noncritical _ (hdΩ hz),
      fun _ hz => (hφ j).real _ (hdΩ hz)⟩
  have hi' (j : ι) : InjOn (φ j) D := (hi j).mono hdΩ
  have hp' : Paths f J L T X :=
    ⟨hp.time, hp.start, fun x hx u hu => hdL (hk (hp.inside x hx u hu)), hp.equation⟩
  obtain ⟨N, t, w, hn, ht, ht', hfinal, hl, ha, hend, hnode, hpre⟩ :=
    hf.follow ho hL hLΩ hp' (lt_min he hr)
  have hε : min ε r ≤ ε := min_le_left _ _
  have hnear (n : ℕ) (hn : n ≤ N) (x : ℂ) (hx : x ∈ J) (y : ℂ)
      (hy : ‖y - X (n * t) x‖ ≤ min ε r) :
      y ∈ D ∧ ‖y - X (n * t) x‖ ≤ ε := by
    have htime : (n : ℝ) * t ∈ Icc 0 T :=
      ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht.le).trans_eq hfinal⟩
    refine ⟨hs ?_, hy.trans hε⟩
    apply closedBall_subset_cthickening (hp.inside x hx _ htime) r
    rw [mem_closedBall, dist_eq_norm]
    exact hy.trans (min_le_right _ _)
  have htrack : Tracking D J T X ε N t w :=
    ⟨hn, ht, ht'.trans hε, hfinal, ha, fun x hx => (hend _ hx).trans hε,
      fun n hn x hx => hnear n hn x hx _ (hnode n hn x hx).2,
      fun n hn u v hw x hx => hnear n hn.le x hx _ (hpre n hn u v hw x hx).2⟩
  refine ⟨N, t, w, htrack, ?_⟩
  have hw (A : ℂ → ℂ) (hA : A ∈ w) : Letter Ω φ L ε A :=
    (hl A hA).mono (Subset.refl _) hε
  filter_upwards [pad_finite hw hLΩ hφ hi i] with m hpad
  obtain ⟨c, hv⟩ := Encoding.choose_encoding hpad
  have hJ : J ⊆ D := by
    intro x hx
    exact hp.start x hx ▸ hk (hp.inside x hx 0 ⟨le_rfl, hp.time.le⟩)
  refine ⟨c, hv, hv.execute hdL hφ' hi' hJ ?_⟩
  intro n hn' u v heq x hx
  exact (hnear n hn'.le x hx _ (hpre n hn' u v heq x hx).2).1

end AnalyticOverlaps.Field
