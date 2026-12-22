import CutOverlaps.HistoryPaired

/-! The local construction gives exactly the DiskAction used in the
conditional return package. From this statement on the original
packing, calibration and information estimates apply unchanged. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open HolomorphicOverlaps.Packet

variable {ι κ : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ e R : ℝ} {m : ℕ}
  {A : Layout κ} {p : ℂ} {b : κ → κ} {W : κ → List (Packet ι)}

theorem Surface.bounds [Finite κ] (ctx : Surface Ω φ D L) (h : Paired Ω φ D L (δ / 2) m A b e W)
    (hg : ∀ i, Regular Ω (φ i))
    (ha : A.Room p R e) (he : 0 < e) : ∃ c, DiskAction Ω φ D L δ m A b e c W := by
  have hc (s : κ) : IsCompact (A.allowed (b s) e) := (ha.packing he.le (b s)).compact
  have hl : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ s, LowerOn (A.allowed (b s) e) (eval (W s)) c ∧
      ∀ z ∈ A.allowed (b s) e, c ≤ ‖deriv (eval (W s)) z‖ :=
    eventually_all.mpr fun s => ctx.lower (h.words s) (hc s) (h.disks s).inside
  obtain ⟨c, hm, h₁, h₂⟩ := (hl.and (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < 1 / 4
    from Ioo_mem_nhdsGT (by norm_num))).exists
  refine ⟨c, h, h₁, h₂, fun s => ctx.safe_on (h.words s) hg (hc s) (h.disks s).inside,
    fun s => ctx.analytic (h.words s), ?_, ?_,
    fun s => (hm s).1, fun s => (hm s).2, fun s _ => ctx.lipschitz (h.disks s) (h.words s)⟩
  · intro s
    rw [h.inverse]
    exact ctx.inverse (h.words s)
  intro s i j hi hj hne
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hxy := ctx.univalent (h.words s) ((h.disks s).inside (A.into_allowed hj _ hy))
    ((h.disks s).inside (A.into_allowed hi _ hx)) heq
  exact disjoint_left.mp (ha.apart _ _ hne) hx (hxy ▸ hy)

theorem Arena.disk_action [Finite κ] (ctx : Arena Ω φ D L p R) (i : ι)
    (hg : ∀ i, Regular Ω (φ i)) (ha : A.Room p R 0)
    (hi : Function.Involutive b) (hn : ∀ s, b s ≠ s) :
    ∃ e > 0, A.Room p R e ∧ ∀ δ > 0, ∀ᶠ m : ℕ in atTop, ∃ W c,
      Packet.DiskAction Ω φ D L δ m A b e c W := by
  obtain ⟨r, hr, hv⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ha.enlarge).exists
  let e := r / 3
  have he : 0 < e := by unfold e; positivity
  have hsmall := hv.smaller (by unfold e; linarith : e ≤ r)
  have hlarge := hv.smaller (by unfold e; linarith : e + e + e ≤ r)
  refine ⟨e, he, hsmall, ?_⟩
  intro δ hδ
  filter_upwards [ctx.pair_all i he hlarge hi hn (half_pos hδ)] with m hm
  obtain ⟨W, hw⟩ := hm
  exact ⟨W, ctx.toSurface.bounds hw hg hsmall he⟩

end CutOverlaps.History
