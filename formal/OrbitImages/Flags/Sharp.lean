import OrbitImages.Flags.Estimate
import OrbitImages.Flags.Extremal

/-! Sharpness at the prescribed endpoint value, and existence of
a maximizing nested pair even when the family of subspaces is infinite. -/

open Set OrbitImages.ConnectedRank

namespace OrbitFlags

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
  {s : Sym r ι} {v : L} {k d : ℝ}

theorem test_iff_admissible (hm : s.PreservesMeets) (h0 : r.val ⊥ = 0)
    (hd : 0 ≤ d) (hk : k ≤ r.dim ⊤) :
    Test s v k d ↔ ∀ f, Admissible s f → f ⊤ = k → f v ≤ d := by
  constructor
  · intro h f hf he
    simpa [he] using h.estimate h0 hd hk hf
  · intro h a b ha hb _ hak hkb
    exact h _ (pair_admissible hm h0 ha hb hak hkb) (pair_total hak hkb)

structure Across (s : Sym r ι) (k : ℝ) (a b : L) : Prop where
  left : s.Fixed a
  right : s.Fixed b
  nested : a ≤ b
  low : r.dim a ≤ k
  high : k ≤ r.dim b

theorem pair_max (s : Sym r ι) (v : L) (h0 : r.val ⊥ = 0)
    (hk0 : 0 ≤ k) (hk : k ≤ r.dim ⊤) :
    ∃ a b, Across s k a b ∧ Test s v k (pair r a b k v) := by
  let pt (x : L) := (r.val x, r.val (v ⊓ x))
  let S := {p : (ℕ × ℕ) × (ℕ × ℕ) | ∃ a b, Across s k a b ∧ p = (pt a,pt b)}
  have hf : S.Finite := by
    have H := (finite_Iic (r.val ⊤)).prod (finite_Iic (r.val ⊤))
    have hpt (x : L) : pt x ∈ Iic (r.val ⊤) ×ˢ Iic (r.val ⊤) :=
      ⟨r.strict.monotone le_top,r.strict.monotone le_top⟩
    apply (H.prod H).subset
    rintro _ ⟨a,b,_,rfl⟩
    exact ⟨hpt a,hpt b⟩
  have hn : S.Nonempty :=
    ⟨_, ⊥, ⊤, ⟨s.bot,s.top,bot_le,by simpa [Rank.dim,h0] using hk0,hk⟩,rfl⟩
  let score (p : (ℕ × ℕ) × (ℕ × ℕ)) := interp k p.1.1 p.2.1 p.1.2 p.2.2
  obtain ⟨p, ⟨a,b,hab,rfl⟩, hm⟩ := Set.exists_max_image S score hf hn
  refine ⟨a,b,hab,?_⟩
  intro x y hx hy hxy hxk hky
  exact hm _ ⟨x,y,⟨hx,hy,hxy,hxk,hky⟩,rfl⟩

omit [BoundedOrder L] in
theorem pair_nonneg (v : L) {a b : L} (h : Across s k a b) : 0 ≤ pair r a b k v := by
  obtain ⟨hq,hq',_⟩ := weights h.low h.high
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq') (r.nonneg _)) (mul_nonneg hq (r.nonneg _))

end OrbitFlags
