import OrbitImages.Range.Model

/-! Elementary bounds for unobserved and observed dimensions. -/

open OrbitFlags OrbitImages.ConnectedRank

namespace OrbitRange

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*}
  {r : Rank L} {S : Sym r ι} {s : ℝ} {a b : L}

omit [BoundedOrder L] in
theorem quotient_nonneg (h : Across S s a b) (v : L) : 0 ≤ s - pair r a b s v := by
  have hm : pair r a b s v ≤ min s (r.dim v) :=
    interp_bound h.low h.high (r.mono inf_le_right) (r.mono inf_le_right)
      (r.mono inf_le_left) (r.mono inf_le_left)
  exact sub_nonneg.mpr (hm.trans (min_le_left _ _))

theorem quotient_le (h : Across S s a b) (v : L) :
    s - pair r a b s v ≤ r.dim ⊤ - r.dim v := by
  have hb (x : L) : r.dim x - r.dim (v ⊓ x) ≤ r.dim ⊤ - r.dim v := by
    linarith [r.sum v x,r.mono (le_top : v ⊔ x ≤ ⊤)]
  obtain ⟨hq,hq',he⟩ := weights h.low h.high
  have hx := mul_le_mul_of_nonneg_left (hb a) (sub_nonneg.mpr hq')
  have hy := mul_le_mul_of_nonneg_left (hb b) hq
  unfold pair interp
  linarith

theorem quotient_bot (h0 : r.val ⊥ = 0) (a b : L) (s : ℝ) :
    s - pair r a b s ⊥ = s := by simp [pair,interp,Rank.dim,h0]

theorem quotient_top (h : Across S s a b) : s - pair r a b s ⊤ = 0 :=
  sub_eq_zero.mpr (pair_total h.low h.high).symm

namespace Model

variable (M : Model S)

theorem nonneg (hs : 0 ≤ s) (hd : s ≤ r.dim ⊤) : 0 ≤ M.lower s := by
  obtain ⟨p,hp,h⟩ := M.attain hs hd
  rw [← h]
  exact add_nonneg (Nat.cast_nonneg _) (quotient_nonneg hp.2 _)

theorem lower_le (hs : 0 ≤ s) (hd : s ≤ r.dim ⊤) : M.lower s ≤ M.upper s := by
  have h : Across S s ⊥ ⊤ := ⟨S.bot,S.top,bot_le,by simpa [Rank.dim,M.zero] using hs,hd⟩
  have hbot := M.compare (p := ⟨⊥,⊥,⊤⟩) (s := s) ⟨M.bot,h⟩
  have htop := M.compare (p := ⟨⊤,⊥,⊤⟩) (s := s) ⟨M.top,h⟩
  simp only [cost, M.rank_bot, Nat.cast_zero, zero_add, quotient_bot M.zero] at hbot
  simp only [cost,quotient_top h,add_zero] at htop
  exact le_min hbot htop

theorem lower_zero : M.lower 0 = 0 :=
  le_antisymm ((M.lower_le le_rfl (r.nonneg _)).trans (min_le_left _ _))
    (M.nonneg le_rfl (r.nonneg _))

theorem lower_top : M.lower (r.dim ⊤) = M.rank ⊤ := by
  refine le_antisymm ((M.lower_le (r.nonneg _) le_rfl).trans (min_le_right _ _)) ?_
  obtain ⟨p,hp,he⟩ := M.attain (r.nonneg ⊤) le_rfl
  rw [← he]
  have hm : pair r p.a p.b (r.dim ⊤) p.v ≤ min (r.dim ⊤) (r.dim p.v) :=
    interp_bound hp.2.low hp.2.high (r.mono inf_le_right) (r.mono inf_le_right)
      (r.mono inf_le_left) (r.mono inf_le_left)
  unfold cost
  linarith [hm.trans (min_le_right _ _), M.rank_recovery p.v]

end Model
end OrbitRange
