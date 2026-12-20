import HolomorphicOverlaps.PlanePairs

/-!
# Uniform two-sided bounds on the union of the allowed inputs

A lower bound on each disk alone would not control points from distinct
disks. Here a single constant works on each entire allowed union, for
every label. The upper estimate applies separately on each enlarged disk.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι κ : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ e R c : ℝ} {m : ℕ}
  {A : Layout κ} {p : ℂ} {b : κ → κ} {W : κ → List (Packet ι)}

namespace Packet

structure DiskAction (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L : Set ℂ) (δ : ℝ) (m : ℕ)
    (A : Layout κ) (b : κ → κ) (e c : ℝ) (W : κ → List (Packet ι)) : Prop
    extends Paired Ω φ D L (δ / 2) m A b e W where
  lower_pos : 0 < c
  lower_lt : c < 1 / 4
  safe_paths : ∀ s, safe D φ (W s) (A.allowed (b s) e)
  analytic : ∀ s, AnalyticOnNhd ℂ (eval (W s)) (domain D (W s))
  reverse : ∀ s, LeftInvOn (eval (W (b s))) (eval (W s)) (domain D (W s))
  distinct : ∀ s i j, i ≠ b s → j ≠ b s → i ≠ j →
    Disjoint (eval (W s) '' A.disk i e) (eval (W s) '' A.disk j e)
  lower : ∀ s, LowerOn (A.allowed (b s) e) (eval (W s)) c
  derivative : ∀ s z, z ∈ A.allowed (b s) e → c ≤ ‖deriv (eval (W s)) z‖
  contraction : ∀ s j, j ≠ b s → ∀ x ∈ A.disk j e, ∀ y ∈ A.disk j e,
    ‖eval (W s) x - eval (W s) y‖ ≤ (1 / 4) * ‖x - y‖

lemma DiskAction.small (h : DiskAction Ω φ D L δ m A b e c W) (hd : 0 < δ)
    (s : κ) (u : Packet ι) (hu : u ∈ W s) (z : ℂ) (hz : z ∈ L) :
    ‖u.act z - z‖ < δ ∧ ‖u.undo z - z‖ < δ := by
  have hv := h.words s u hu
  exact ⟨(hv.small z hz).trans_lt (half_lt_self hd), (hv.smallRev z hz).trans_lt (half_lt_self hd)⟩

theorem Paired.bounds [Finite κ] (h : Paired Ω φ D L (δ / 2) m A b e W)
    (ctx : Stage Ω φ D L) (hg : ∀ i, Regular Ω (φ i))
    (ha : A.Room p R e) (he : 0 < e) : ∃ c, DiskAction Ω φ D L δ m A b e c W := by
  have hc (s : κ) : IsCompact (A.allowed (b s) e) := (ha.packing he.le (b s)).compact
  have hl : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ s, LowerOn (A.allowed (b s) e) (eval (W s)) c ∧
      ∀ z ∈ A.allowed (b s) e, c ≤ ‖deriv (eval (W s)) z‖ :=
    eventually_all.mpr fun s => (h.words s).lower ctx (hc s) (h.disks s).inside
  obtain ⟨c, hm, h₁, h₂⟩ := (hl.and (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < 1 / 4
    from Ioo_mem_nhdsGT (by norm_num))).exists
  exact ⟨c, h, h₁, h₂, fun s => (h.words s).safe_on ctx hg (hc s) (h.disks s).inside,
    fun s => (h.words s).analytic ctx, h.undo ctx, fun _ _ _ => h.separate ctx ha,
    fun s => (hm s).1, fun s => (hm s).2, fun s _ => (h.disks s).lipschitz (h.words s) ctx⟩

end Packet

theorem Stage.disk_action [Finite κ] (ctx : Stage Ω φ D L) (i : ι)
    (hg : ∀ i, Regular Ω (φ i)) (hd : closedBall p R ⊆ D) (ha : A.Room p R 0)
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
  filter_upwards [Packet.pair_all ctx i hd he hlarge hi hn (half_pos hδ)] with m hm
  obtain ⟨W, hw⟩ := hm
  exact ⟨W, hw.bounds ctx hg hsmall he⟩

end HolomorphicOverlaps
