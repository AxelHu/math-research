import HolomorphicOverlaps.PlaneReach

/-!
# Autonomous quadratic paths and their actual readings

Every prefix of the comparison list stays in the chosen invariant
domain. Both the positive and the reversed original-letter readings
are legal paths, including at all padded letters.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω D L J K : Set ℂ} {φ : ι → ℂ → ℂ}
  {a b c : ℂ} {T : ℝ} {X : ℝ → ℂ → ℂ}

theorem Stage.flow (ctx : Stage Ω φ D L) (hc : IsCompact K) (hk : K ⊆ D)
    (hp : Paths (quadratic a b c) J K T X) : Reach Ω φ D L J (X T) := by
  intro ε he
  obtain ⟨r, hr, hs⟩ := hc.exists_cthickening_subset_open ctx.inner hk
  have hp' : Paths (quadratic a b c) J L T X :=
    ⟨hp.time, hp.start, fun x hx u hu => ctx.guard (hk (hp.inside x hx u hu)), hp.equation⟩
  obtain ⟨N, t, w, _, ht, _, hfinal, hl, _, hend, _, hpre⟩ :=
    (ctx.available a b c).follow ctx.ambient ctx.compact ctx.outer hp'
      (lt_min (half_pos he) hr)
  have hε : min (ε / 2) r < ε := (min_le_left _ _).trans_lt (half_lt_self he)
  have hw : SmallList Ω φ L (min (ε / 2) r) w := hl
  refine ⟨copies w N, (hw.mono hε.le).copies N, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ D := hp.start x hx ▸ hk (hp.inside x hx 0 ⟨le_rfl, hp.time.le⟩)
    apply Keeps.copies hx'
    intro n hn u v heq
    have htime : (n : ℝ) * t ∈ Icc 0 T :=
      ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) ht.le).trans_eq hfinal⟩
    apply hs
    apply closedBall_subset_cthickening (hp.inside x hx _ htime) r
    rw [mem_closedBall, dist_eq_norm]
    exact (hpre n hn u v heq x hx).2.trans (min_le_right _ _)
  intro x hx
  rw [run_copies, dist_eq_norm]
  exact (hend x hx).trans_lt hε

theorem Stage.read_flow (ctx : Stage Ω φ D L) (hc : IsCompact K) (hk : K ⊆ D)
    (hp : Paths (quadratic a b c) J K T X) (i : ι) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ w : List (Packet ι), Packet.valid Ω φ L ε m w ∧
      J ⊆ Packet.domain D w ∧ AnalyticOnNhd ℂ (Packet.eval w) J ∧
      InjOn (Packet.eval w) J ∧ ∀ x ∈ J, dist (Packet.eval w x) (X T x) < ε ∧
        Walk D φ (Packet.code w) x (Packet.eval w x) ∧
        Walk D φ (Packet.code (Packet.turn w)) (Packet.eval w x) x := by
  filter_upwards [(ctx.flow hc hk hp).package ctx i he] with m h
  obtain ⟨w, hw, hs, hu⟩ := h
  refine ⟨w, hw, hs, (hw.analytic ctx).mono hs, (hw.univalent ctx).mono hs, ?_⟩
  intro x hx
  obtain ⟨hm, hv, hy⟩ := hw.itinerary ctx (hs hx)
  refine ⟨hu x hx, hy, ?_⟩
  have hback := (hw.turned.itinerary ctx hm).2.2
  rwa [hv] at hback

end HolomorphicOverlaps
