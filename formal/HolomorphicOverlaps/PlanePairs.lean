import HolomorphicOverlaps.PlaneSafe

/-!
# Synchronizing the inverse pairs

The enlarged disks are chosen once, independently of the precision
and of the common positive-word length. Every finite fixed-point-free
involution is admitted.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι κ : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ e R : ℝ} {m : ℕ}
variable {A : Layout κ} {p : ℂ} {b : κ → κ} {W : κ → List (Packet ι)}

structure Paired (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L : Set ℂ) (δ : ℝ) (m : ℕ)
    (A : Layout κ) (b : κ → κ) (e : ℝ) (W : κ → List (Packet ι)) : Prop where
  positive : 0 < m
  words : ∀ s, valid Ω φ L δ m (W s)
  inverse : ∀ s, W (b s) = turn (W s)
  disks : ∀ s, Attracts D (W s) A s (b s) e

lemma Paired.undo (h : Paired Ω φ D L δ m A b e W) (ctx : Stage Ω φ D L) (s : κ) :
    LeftInvOn (eval (W (b s))) (eval (W s)) (domain D (W s)) := by
  rw [h.inverse]
  exact (h.words s).inverse ctx

lemma Paired.image (h : Paired Ω φ D L δ m A b e W) (ctx : Stage Ω φ D L) (s : κ) :
    eval (W s) '' domain D (W s) = domain D (W (b s)) := by
  rw [h.inverse]
  exact (h.words s).image_domain ctx

lemma Paired.separate (h : Paired Ω φ D L δ m A b e W) (ctx : Stage Ω φ D L)
    (ha : A.Room p R e) {s i j : κ} (hi : i ≠ b s) (hj : j ≠ b s) (hne : i ≠ j) :
    Disjoint (eval (W s) '' A.disk i e) (eval (W s) '' A.disk j e) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hxy := (h.words s).univalent ctx ((h.disks s).inside (A.into_allowed hj _ hy))
    ((h.disks s).inside (A.into_allowed hi _ hx)) he
  exact disjoint_left.mp (ha.apart _ _ hne) hx (hxy ▸ hy)

variable [Finite κ]

theorem pair_all (ctx : Stage Ω φ D L) (i : ι) (hb : closedBall p R ⊆ D)
    (he : 0 < e) (ha : A.Room p R (e + e + e))
    (hi : Function.Involutive b) (hn : ∀ s, b s ≠ s) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ W, Paired Ω φ D L δ n A b e W := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.mpr (fun s => ctx.pair i hb he ha s (b s) hd)] with n hn' hg
  choose v hv hf hr' using hg
  let W (s : κ) := if e s < e (b s) then v s else turn (v (b s))
  refine ⟨W, hn', ?_, ?_, ?_⟩
  · intro s
    unfold W
    split
    · exact hv s
    exact (hv (b s)).turned
  · intro s
    unfold W
    rw [hi s]
    rcases (e.injective.ne (hn s)).lt_or_gt with h|h
    · rw [if_pos h, if_neg h.not_gt, turn_turn]
    rw [if_neg h.not_gt, if_pos h]
  intro s
  unfold W
  split
  · exact hf s
  simpa only [hi s] using hr' (b s)

end HolomorphicOverlaps.Packet
