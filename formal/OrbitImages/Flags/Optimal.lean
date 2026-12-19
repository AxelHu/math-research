import OrbitImages.Flags.Bracket

/-! The entire sharp bound at every real rank is obtained by
interpolating the unique bracket in a single, rank-independent chain. -/

namespace OrbitFlags

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
  {s : Sym r ι} {v a b : L} {k d : ℝ}

theorem opt_bracket (s : Sym r ι) (v : L) (h0 : r.val ⊥ = 0)
    (hk0 : 0 ≤ k) (hk : k ≤ r.dim ⊤) :
    ∃ a b, Bracket s v k a b ∧ Test s v k (pair r a b k v) := by
  obtain ⟨c,e,hce,hmax⟩ := pair_max s v h0 hk0 hk
  let d := pair r c e k v
  obtain ⟨t,_,_,ht⟩ := hmax.support h0 (pair_nonneg v hce) hk
  let tight (x : L) := r.dim (v ⊓ x) = d + t * (r.dim x - k)
  have toBest (x : L) (hx : s.Fixed x) (h : tight x) : Best s v t x := by
    refine ⟨hx,?_⟩
    intro y hy
    unfold tight at h
    dsimp [d] at h
    linarith [ht y hy]
  have htri := tight_points hce.low hce.high (ht c hce.left) (ht e hce.right) rfl
  obtain ⟨x,y,hx,hy,hxk,hky,hxt⟩ :
      ∃ x y, Best s v t x ∧ Best s v t y ∧ r.dim x ≤ k ∧ k ≤ r.dim y ∧ tight x := by
    rcases htri with ⟨h,hc⟩|⟨h,he⟩|⟨hc,he⟩
    · have hf := toBest c hce.left hc
      exact ⟨c,c,hf,hf,h.le,h.ge,hc⟩
    · have hf := toBest e hce.right he
      exact ⟨e,e,hf,hf,h.le,h.ge,he⟩
    · exact ⟨c,e,toBest c hce.left hc,toBest e hce.right he,hce.low,hce.high,hc⟩
  have every (w : L) (hw : Best s v t w) : tight w := by
    unfold tight at hxt ⊢
    linarith [hw.bound x hx.fixed, hx.bound w hw.fixed]
  obtain ⟨m,n,hm⟩ := extremities (show ∃ z, Best s v t z from ⟨x,hx⟩)
  obtain ⟨a,b,hab,ha,hb⟩ := hm.bracket ((r.mono (hm.least _ hx)).trans hxk)
    (hky.trans (r.mono (hm.greatest _ hy)))
  have he : pair r a b k v = d := affine_interp hab.low hab.high (every _ ha) (every _ hb)
  refine ⟨a,b,hab,?_⟩
  rw [he]
  exact hmax

theorem Bracket.criterion (h : Bracket s v k a b) (h0 : r.val ⊥ = 0) :
    Test s v k d ↔ pair r a b k v ≤ d := by
  refine ⟨fun ht => ht _ _ h.left h.right h.nested h.low h.high, ?_⟩
  intro he
  obtain ⟨x,y,hxy,hm⟩ := opt_bracket s v h0 ((r.nonneg a).trans h.low)
    (h.high.trans (r.mono le_top))
  obtain ⟨rfl,rfl⟩ := h.unique hxy
  intro c e hc he' hce hck hke
  exact (hm c e hc he' hce hck hke).trans he

end OrbitFlags
