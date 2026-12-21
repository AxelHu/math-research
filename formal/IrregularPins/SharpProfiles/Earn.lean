import IrregularPins.SharpProfiles.Bounded
import IrregularPins.SharpProfiles.Propagation

/-! The supremum over all ordered or unordered plans satisfies one-step and long-interval estimates. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {d h q t a b : ℝ} {f : ℝ → ℝ}

theorem earn_mono (P : Parameters d h q t) (F : Profile d t f) :
    MonotoneOn (earn f d h q) (Icc (0:ℝ) 1) := by
  intro x _ y hy hxy
  apply csSup_le (scores_nonempty f d h q x)
  rintro _ ⟨l,H,rfl⟩
  exact le_csSup (scores_bdd P F hy.1 hy.2) ⟨l,H.extend hxy,rfl⟩

theorem earn_zero (P : Parameters d h q t) (F : Profile d t f) : earn f d h q 0 = 0 := by
  refine le_antisymm (csSup_le (scores_nonempty f d h q 0) ?_)
    (le_csSup (scores_bdd P F le_rfl zero_le_one) (scores_zero _ _ _ _ _))
  simpa only [mul_zero] using scores_bound P F le_rfl zero_le_one

/-- Append one charged interval without assuming that an extremizer exists. -/
theorem earn_step (P : Parameters d h q t) (F : Profile d t f)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hr : 2*b ≤ 1+a) :
    earn f d h q a + M f h q a b ≤ earn f d h q b := by
  rw [← le_sub_iff_add_le]
  apply csSup_le (scores_nonempty f d h q a)
  rintro _ ⟨l,H,rfl⟩
  have h₁ : ((⟨a,a,b⟩ :: l).map (price f d h q)).sum ≤ earn f d h q b :=
    le_csSup (scores_bdd P F (ha.trans hab.le) hb) ⟨_,H.add ha hab hr,rfl⟩
  rw [List.map_cons,List.sum_cons] at h₁
  change M f h q a b - L f (d-1) a a + _ ≤ _ at h₁
  rw [L_self F _ ha (hab.le.trans hb),sub_zero] at h₁
  exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans h₁)

theorem earn_debt (P : Parameters d h q t) (F : Profile d t f) {u v : ℝ}
    (H : First (debt f q) v) (hu : 0 ≤ u) (huv : u ≤ v)
    (hm : ∀ y ∈ Icc u v, debt f q u ≤ debt f q y) :
    earn f d h q u + q*(v-u) ≤ earn f d h q v := by
  refine gain (F.debt_cont q) H hu huv hm _ _ (earn_mono P F) ?_
  intro x y hx hxy hy hr hmin
  apply le_trans _ (earn_step P F hx hxy hy hr)
  rw [← L_debt F hx hxy.le hy hmin]
  exact add_le_add le_rfl (le_max_left _ _)

/-- Subdivide to the right of a, staying away from the final endpoint.
The induction parameter only bounds the number of intervals needed. -/
theorem short_walk {G R : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hs : ∀ {x y}, 0 ≤ x → x < y → y ≤ 1 → 2*y ≤ 1+x → G x+(R y-R x) ≤ G y) :
    G a+(R b-R a) ≤ G b := by
  have hp : 0 < 1-b := by linarith
  have hn (n : ℕ) (x : ℝ) (hax : a ≤ x) (hxb : x ≤ b)
      (hh : x-a ≤ (n:ℝ)*(1-b)) : G a+(R x-R a) ≤ G x := by
    induction n generalizing x with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hh
      simp [le_antisymm hax (sub_nonpos.mp hh)]
    | succ n ih =>
      rcases hax.eq_or_lt with he|hl
      · simp [he]
      let y := max a (x-(1-b))
      have hy : y < x := max_lt hl (sub_lt_self _ hp)
      have ha' : a ≤ y := le_max_left _ _
      have hx' : x-(1-b) ≤ y := le_max_right _ _
      have hlen : y-a ≤ (n:ℝ)*(1-b) := by
        rw [sub_le_iff_le_add]
        refine max_le (le_add_of_nonneg_left (by positivity)) ?_
        rw [Nat.cast_succ] at hh
        linarith only [hh]
      linarith only [ih y ha' (hy.le.trans hxb) hlen,hs (ha.trans ha') hy (hxb.trans hb.le)
        (by linarith only [hx',hxb])]
  obtain ⟨n,h⟩ := exists_nat_ge ((b-a)/(1-b))
  exact hn n b hab le_rfl ((div_le_iff₀ hp).mp h)

/-- The missing right endpoint has no cost. Continuity is only required
of the telescoping comparison R, never of the plan supremum G. -/
theorem long_walk {G R : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hg : MonotoneOn G (Icc (0:ℝ) 1)) (hc : ContinuousOn R (Icc 0 1))
    (hs : ∀ {x y}, 0 ≤ x → x < y → y ≤ 1 → 2*y ≤ 1+x → G x+(R y-R x) ≤ G y) :
    G a+(R b-R a) ≤ G b := by
  rcases hab.eq_or_lt with he|hl
  · simp [he]
  suffices b ∈ Icc a b ∧ G a+(R b-R a) ≤ G b from this.2
  refine close_right hl (p:=fun x => x ∈ Icc a b ∧ G a+(R x-R a) ≤ G b) ?_ ?_
  · exact isClosed_Icc.isClosed_le (continuousOn_const.add
      ((hc.mono (Icc_subset_Icc ha hb)).sub continuousOn_const)) continuousOn_const
  · intro x hx
    exact ⟨⟨hx.1,hx.2.le⟩,(short_walk ha hx.1 (hx.2.trans_le hb) hs).trans
      (hg ⟨ha.trans hx.1,hx.2.le.trans hb⟩ ⟨ha.trans hab,hb⟩ hx.2.le)⟩

end SharpProfiles
