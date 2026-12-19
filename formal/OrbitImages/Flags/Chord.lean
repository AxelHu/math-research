import OrbitImages.Flags.Blocks

/-! The flag estimates glue at any internal maximizer. If the
endpoint chord dominates the interval already, just its two endpoints suffice. -/

namespace OrbitFlags

variable {L : Type*} [Lattice L] {ι : Type*} {r : Rank L}
    {s : Sym r ι} {a b c : L} {l t u : ℝ} {f : L → ℝ} {w z : Blocks L}

theorem cost_split (r : Rank L) (f : L → ℝ) (a b c : L) (l t u : ℝ) (v : L) :
    cost r f a b l u v = cost r f a c t u v + cost r f c b l t v := by
  unfold cost
  ring

theorem Majorant.join (hw : Majorant s f a c t u w) (hz : Majorant s f c b l t z)
    (hac : a ≤ c) (hcb : c ≤ b) : Majorant s f a b l u (w ++ z) := by
  refine ⟨hw.toFlag.append hz.toFlag hac hcb, ?_, ?_, ?_⟩
  · rw [mass_append, hw.total, hz.total]
    ring
  · intro v
    rw [cost_split r f a b c l t u v, value_append]
    exact add_le_add (hw.dominates v) (hz.dominates v)
  · intro v hv
    rw [cost_split r f a b c l t u v, value_append, hw.tight v (hcb.trans hv), hz.tight v hv]

theorem meet_chord (hf : Super f) (hab : a ≤ b)
    (hch : ∀ x, a ≤ x → x ≤ b → f x - f a ≤ t * (r.dim x - r.dim a))
    (v : L) :
    f (v ⊓ b) - f (v ⊓ a) ≤ t * (r.dim (v ⊓ b) - r.dim (v ⊓ a)) := by
  have hi : (v ⊓ b) ⊓ a = v ⊓ a := by rw [inf_assoc, inf_eq_right.mpr hab]
  have he := r.sum (v ⊓ b) a
  have hs := hf (v ⊓ b) a
  rw [hi] at he hs
  have h := hch ((v ⊓ b) ⊔ a) le_sup_right (sup_le inf_le_right hab)
  have hd : r.dim ((v ⊓ b) ⊔ a) - r.dim a = r.dim (v ⊓ b) - r.dim (v ⊓ a) := by
    linarith
  rw [hd] at h
  linarith

theorem chord (hf : Super f) (ha : s.Fixed a) (hb : s.Fixed b) (hab : a ≤ b)
    (hl : l ≤ t) (hu : t ≤ u)
    (he : f b - f a = t * (r.dim b - r.dim a))
    (hch : ∀ x, a ≤ x → x ≤ b → f x - f a ≤ t * (r.dim x - r.dim a)) :
    Majorant s f a b l u [(a,u-t), (b,t-l)] := by
  refine ⟨Flag.ends ha hb hab (sub_nonneg.mpr hu) (sub_nonneg.mpr hl), ?_, ?_, ?_⟩
  · simp [mass]
  · intro v
    simp only [cost, value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [meet_chord hf hab hch v]
  · intro v hv
    simp only [cost, value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      inf_eq_right.mpr hv, inf_eq_right.mpr (hab.trans hv)]
    linarith

end OrbitFlags
