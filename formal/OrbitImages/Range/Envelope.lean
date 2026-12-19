import OrbitImages.Range.Bounds

/-! Price is the exact minimum over the flag envelope of every eligible
kernel. This transfers an attained analytic price once the geometric
dimension formula has been established. -/

open OrbitFlags

namespace OrbitRange.Model

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*}
    {r : Rank L} {S : Sym r ι} (M : Model S) {s t : ℝ} {v : L}

theorem envelope_test (hv : M.kernels v) :
    Test S v s ((M.rank v : ℝ) + s - M.lower s) := by
  intro a b ha hb hab hak hkb
  have hm := M.compare (p := ⟨v,a,b⟩) (s := s) ⟨hv,ha,hb,hab,hak,hkb⟩
  change M.lower s ≤ M.rank v + (s - pair r a b s v) at hm
  change pair r a b s v ≤ _
  linarith

theorem budget (hs : 0 ≤ s) (hd : s ≤ r.dim ⊤) (v : L) :
    0 ≤ (M.rank v : ℝ) + s - M.lower s := by
  have h := (M.lower_le hs hd).trans (min_le_left _ _)
  linarith [Nat.cast_nonneg (α := ℝ) (M.rank v)]

theorem bound {f : L → ℝ} (hf : Admissible S f) (he : f ⊤ = s) (hv : M.kernels v) :
    M.lower s ≤ M.rank v + (s - f v) := by
  have hs : 0 ≤ s := by
    have h := hf.endpoints.lower ⊥ le_rfl le_top
    simpa [he,hf.zero] using h
  have hd : s ≤ r.dim ⊤ := by
    have h := hf.endpoints.upper ⊤ bot_le le_rfl
    simpa [he,hf.zero,Rank.dim,M.zero] using h
  have h := (M.envelope_test hv).estimate M.zero (M.budget hs hd v) hd hf
  rw [he,sub_self,max_self,add_zero] at h
  linarith

theorem lower_step (hs : 0 ≤ s) (hd : s ≤ r.dim ⊤) (ht : 0 ≤ t) (he : t ≤ r.dim ⊤) :
    M.lower s - max (s-t) 0 ≤ M.lower t := by
  obtain ⟨p,hp,hc⟩ := M.attain ht he
  obtain ⟨u,hu,hu',hf⟩ := (M.envelope_test hp.1 (s := s)).support M.zero
    (M.budget hs hd p.v) hd
  have hx := hf p.a hp.2.left
  have hy := hf p.b hp.2.right
  obtain ⟨hq,hq',hh⟩ := weights hp.2.low hp.2.high
  have hline : pair r p.a p.b t p.v ≤ M.rank p.v + s - M.lower s + u * (t-s) := by
    unfold pair OrbitImages.ConnectedRank.interp
    linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hq'),
      mul_le_mul_of_nonneg_left hy hq, congrArg (fun z => u * z) hh]
  have hsl : (1-u) * (s-t) ≤ max (s-t) 0 := by
    rcases le_total 0 (s-t) with h|h
    · rw [max_eq_left h]
      exact mul_le_of_le_one_left h (sub_le_self _ hu)
    · rw [max_eq_right h]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') h
  rw [← hc]
  unfold cost
  linarith

theorem lower_increment (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ r.dim ⊤) :
    M.lower s ≤ M.lower t ∧ M.lower t ≤ M.lower s + (t-s) := by
  have hx := M.lower_step hs (hst.trans ht) (hs.trans hst) ht
  have hy := M.lower_step (hs.trans hst) ht hs (hst.trans ht)
  rw [max_eq_right (sub_nonpos.mpr hst),sub_zero] at hx
  rw [max_eq_left (sub_nonneg.mpr hst)] at hy
  exact ⟨hx,by linarith⟩

end OrbitRange.Model
