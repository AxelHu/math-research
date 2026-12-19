import OrbitImages.Range.Envelope

/-! Worst loss occurs at the output rank. For integer observations
there is a dimension-dependent gap between zero and a positive worst loss. -/

open OrbitFlags

namespace OrbitRange.Model

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
  {S : Sym r ι} (M : Model S)

theorem worst {s : ℝ} (hs : 0 ≤ s) (hd : s ≤ r.dim ⊤) :
    M.upper s - M.lower s ≤ M.rank ⊤ - M.lower (M.rank ⊤) := by
  have hk : (M.rank ⊤ : ℝ) ≤ r.dim ⊤ := Nat.cast_le.mpr (M.rank_le ⊤)
  rcases le_total s (M.rank ⊤ : ℝ) with h|h
  · rw [upper,min_eq_left h]
    linarith [(M.lower_increment hs h hk).2]
  · rw [upper,min_eq_right h]
    exact sub_le_sub_left (M.lower_increment (Nat.cast_nonneg _) h hd).1 _

theorem equality_iff :
    M.lower (M.rank ⊤) = M.rank ⊤ ↔
    ∀ v, M.kernels v → Test S v (M.rank ⊤) (M.rank v) := by
  have hk : (M.rank ⊤ : ℝ) ≤ r.dim ⊤ := Nat.cast_le.mpr (M.rank_le ⊤)
  constructor
  · intro he v hv
    have h := M.envelope_test (s := M.rank ⊤) hv
    rwa [he, add_sub_cancel_right] at h
  · intro h
    obtain ⟨p,hp,he⟩ := M.attain (Nat.cast_nonneg _) hk
    refine le_antisymm ((M.lower_le (Nat.cast_nonneg _) hk).trans (min_le_right _ _)) ?_
    have hm : pair r p.a p.b (M.rank ⊤) p.v ≤ M.rank p.v :=
      h p.v hp.1 _ _ hp.2.left hp.2.right hp.2.nested hp.2.low hp.2.high
    rw [← he]
    unfold cost
    linarith

theorem universal_iff :
    (∀ s, 0 ≤ s → s ≤ r.dim ⊤ → M.lower s = M.upper s) ↔
    ∀ v, M.kernels v → Test S v (M.rank ⊤) (M.rank v) := by
  rw [← M.equality_iff]
  constructor
  · intro h
    have hk : (M.rank ⊤ : ℝ) ≤ r.dim ⊤ := Nat.cast_le.mpr (M.rank_le ⊤)
    simpa only [upper,min_self] using h _ (Nat.cast_nonneg _) hk
  · intro h s hs hd
    have hm := M.worst hs hd
    exact le_antisymm (M.lower_le hs hd) (by linarith)

theorem loss_gap (hn : 0 < r.val ⊤) (hl : M.lower (M.rank ⊤) < M.rank ⊤) :
    1 / r.dim ⊤ ≤ M.rank ⊤ - M.lower (M.rank ⊤) := by
  have hk : (M.rank ⊤ : ℝ) ≤ r.dim ⊤ := Nat.cast_le.mpr (M.rank_le ⊤)
  obtain ⟨p,hp,he⟩ := M.attain (Nat.cast_nonneg _) hk
  rw [← he,cost] at hl ⊢
  have hp' : (M.rank p.v : ℝ) < pair r p.a p.b (M.rank ⊤) p.v := by linarith
  have ha : r.val p.a ≤ M.rank ⊤ := (Nat.cast_le (α := ℝ)).mp hp.2.low
  have hb : M.rank ⊤ ≤ r.val p.b := (Nat.cast_le (α := ℝ)).mp hp.2.high
  have hgap : (M.rank p.v : ℝ) + 1 / r.dim ⊤ ≤ pair r p.a p.b (M.rank ⊤) p.v :=
    rank_gap hn ha hb (r.strict.monotone le_top) hp'
  linarith

end OrbitRange.Model
