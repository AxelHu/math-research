import CutOverlaps.HistoryModel

/-! Pair the two orientations with a common padding length, as in
PlaneAttract and PlanePairs, using the local model. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open HolomorphicOverlaps.Packet
namespace Arena
variable {ι κ : Type*} [Finite κ] {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ}
  {A : Layout κ} {p : ℂ} {b : κ → κ} {e R δ : ℝ}

theorem pair (ctx : Arena Ω φ D L p R) (i : ι)
    (he : 0 < e) (ha : A.Room p R (e + e + e)) (s t : κ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ w : List (Packet ι), Packet.valid Ω φ L δ m w ∧
      Packet.Attracts D w A s t e ∧ Packet.Attracts D (Packet.turn w) A t s e := by
  let η := min (e / 8) (min (A.radius s) (A.radius t))
  have hη : 0 < η := lt_min (by positivity) (lt_min (ha.pos s) (ha.pos t))
  have hm : 8 * η ≤ e := by
    have hle : η ≤ e / 8 := min_le_left _ _
    linarith
  have hst : η ≤ A.radius s ∧ η ≤ A.radius t := le_min_iff.mp (min_le_right _ _)
  have hpos : 0 ≤ e + e + e := by positivity
  obtain ⟨τ, ht, hu, hv, hh⟩ := ctx.choose_model (ha.packing hpos t) (ha.packing hpos s)
    rfl rfl (ha.bounds t) (ha.bounds s) (ha.exclude hpos s) (ha.exclude hpos t)
    (ha.center_mem hpos s) (ha.center_mem hpos t) (half_pos hη)
  have hk (x : ℂ) (hx : x ∈ A.allowed s (e + e)) :=
    A.allowed_thicken s hx e
  filter_upwards [ctx.read_model i ht hh hu hv (ha.exclude hpos s) he hk hη hδ] with m h
  obtain ⟨w, hw, h₁, h₂⟩ := h
  have hsub := A.allowed_mono t (le_add_of_nonneg_right he.le : e + e ≤ e + e + e)
  exact ⟨w, hw, ctx.toSurface.attract hw he hst.1 hm ⟨hsub.trans h₁.1, h₁.2.mono_left hsub⟩,
    ctx.toSurface.attract hw.turned he hst.2 hm h₂⟩

theorem pair_all (ctx : Arena Ω φ D L p R) (i : ι)
    (he : 0 < e) (ha : A.Room p R (e + e + e))
    (hi : Function.Involutive b) (hn : ∀ s, b s ≠ s) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ W, Paired Ω φ D L δ n A b e W := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.mpr (fun s => ctx.pair i he ha s (b s) hd)] with n hn' hg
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

end Arena
end CutOverlaps.History
