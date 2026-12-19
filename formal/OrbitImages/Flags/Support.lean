import OrbitImages.Flags.Contact
import OrbitImages.Flags.Interpolation

/-! A single common supporting slope is equivalent to all nested
two-subspace tests. Contact at a below-k subspace reduces arbitrary
higher subspaces to their joins with that contact. -/

open OrbitImages.ConnectedRank

namespace OrbitFlags

variable {L : Type*} [Lattice L] {ι : Type*} {r : Rank L}
  {s : Sym r ι} {v : L} {k d : ℝ}

def Test (s : Sym r ι) (v : L) (k d : ℝ) : Prop :=
  ∀ a b, s.Fixed a → s.Fixed b → a ≤ b → r.dim a ≤ k → k ≤ r.dim b →
    interp k (r.dim a) (r.dim b) (r.dim (v ⊓ a)) (r.dim (v ⊓ b)) ≤ d

def Support (s : Sym r ι) (v : L) (k d : ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ x, s.Fixed x → r.dim (v ⊓ x) ≤ d + t * (r.dim x - k)

theorem Support.test (h : Support s v k d) : Test s v k d := by
  obtain ⟨t,_,_,ht⟩ := h
  intro a b ha hb _ hak hkb
  obtain ⟨hq,hq',he⟩ := weights hak hkb
  have hx := mul_le_mul_of_nonneg_left (ht a ha) (sub_nonneg.mpr hq')
  have hy := mul_le_mul_of_nonneg_left (ht b hb) hq
  unfold interp
  linarith [congrArg (fun y => t*y) he]

variable [BoundedOrder L]

theorem Test.support (h : Test s v k d) (h0 : r.val ⊥ = 0)
    (hd : 0 ≤ d) (hk : k ≤ r.dim ⊤) : Support s v k d := by
  rcases le_or_gt k d with hkd|hdk
  · refine ⟨1,zero_le_one,le_rfl,fun x _ => ?_⟩
    linarith [r.mono (inf_le_right : v ⊓ x ≤ x)]
  have hk0 := hd.trans_lt hdk
  obtain ⟨a,t,ha,hak,he,hl⟩ := contact s v hk0 d h0
  have upper (x : L) (hx : s.Fixed x) (hax : a ≤ x) (hkx : k ≤ r.dim x) :
      r.dim (v ⊓ x) ≤ d + t * (r.dim x - k) :=
    right_of_contact hak hkx he (h a x ha hx hax hak.le hkx)
  have htop := upper ⊤ s.top le_top hk
  have hbot : r.dim ⊥ = 0 := by simp [Rank.dim,h0]
  have hlo := hl ⊥ s.bot (hbot.trans_lt hk0)
  rw [inf_bot_eq,hbot] at hlo
  refine ⟨t,?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr (hak.trans_le hk))
    linarith [r.mono (inf_le_inf_left v (le_top : a ≤ ⊤))]
  · apply (mul_le_mul_iff_left₀ hk0).1
    linarith
  · intro x hx
    rcases lt_or_ge (r.dim x) k with hlt|hge
    · exact hl x hx hlt
    have hm := hl (a ⊓ x) (s.meet ha hx) ((r.mono inf_le_left).trans_lt hak)
    have hj := upper (a ⊔ x) (s.join ha hx) le_sup_left (hge.trans (r.mono le_sup_right))
    have ht := (r.tilt (r.meet_super v) t) a x
    linarith

theorem test_iff_support (h0 : r.val ⊥ = 0) (hd : 0 ≤ d) (hk : k ≤ r.dim ⊤) :
    Test s v k d ↔ Support s v k d :=
  ⟨fun h => h.support h0 hd hk, Support.test⟩

end OrbitFlags
