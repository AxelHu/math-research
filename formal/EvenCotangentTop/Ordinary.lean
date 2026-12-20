import EvenCotangentTop.Hub

/-! A peak graph has at most one ordinary high vertex. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g y : Graph ι} {v w h z i b : ι}

theorem Ordinary.stable (hw : Ordinary a g w) (he : lows y = lows g)
    (hp : highPart y w = highPart g w) : Ordinary a y w := by
  exact ⟨by rw [he]; exact hw.high, by simpa only [distinguished, he, hp] using hw.absent⟩

theorem Hub.unique (H : Hub a P g v) (R : Residual a P)
    (hw : Ordinary a g w) (hb : Ordinary a g b) : w = b := by
  by_contra hwb
  have hwv : w ≠ v := by rintro rfl; exact hw.absent H.special
  have hbv : b ≠ v := by rintro rfl; exact hb.absent H.special
  obtain ⟨i, hi, hpair⟩ := H.common R hw.high hwv
  have hn : b ∉ g i := by simp [hpair, hbv, Ne.symm hwb]
  obtain ⟨y, z, hy, m⟩ := R.swap H.peak.mem hi (ne_of_mem_of_not_mem hi hb.high) hn
  have he := R.sameLows H.peak hy hi hn m hb.high
  have hz : z = v := by
    have hold := m.remove
    rw [hpair, mem_insert, mem_singleton] at hold
    rcases hold with h | h
    · exact h
    subst z
    have hlo := R.high hy (show w ∉ lows y from by rw [he]; exact hw.high)
    have hmem : i ∈ g w := R.rules.symm H.peak.mem _ _ m.remove
    rw [m.at_old, card_erase_of_mem hmem, H.tight R hw.high hwv] at hlo
    omega
  subst z
  have hw' := hw.stable he (R.highPart_stable H.peak hy hi hn m hb.high hw.high)
  have hb' := hb.stable he (R.highPart_stable H.peak hy hi hn m hb.high hb.high)
  obtain ⟨k, hk, hdist⟩ :=
    R.touches (H.peak.of_eq hy (congrArg Finset.card he)) (show i ∈ lows y by rwa [he])
  rw [m.at_source, hpair, erase_insert (by simp [hwv.symm]), mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hb'.absent hdist
  exact hw'.absent hdist

theorem Residual.unique (R : Residual a P) (G : Peak P g)
    (hw : Ordinary a g w) (hb : Ordinary a g b) : w = b := by
  obtain ⟨v, hv⟩ := R.findSpecial G
  obtain ⟨_, H, he, hf⟩ := R.makeHub G hv
  exact H.unique R (hw.stable he (hf _ hw.high)) (hb.stable he (hf _ hb.high))

theorem Transfer.isolate (T : Transfer a P g y h v)
    (hw : distinguished a g w) (hwv : w ≠ v)
    (he : v ∈ g w) (hn : h ∉ g w) : Ordinary a y w := by
  have hs := high_single hw T.drop.1 he
  have no : highPart y w = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hm, hl⟩ := mem_sdiff.mp hb
    rw [T.changed, mem_insert] at hl
    have hv : b ≠ v := fun h' => hl (Or.inl h')
    have hnl : b ∉ (lows g).erase h := fun h' => hl (Or.inr h')
    have hmg := (T.reach.fixed w hw.1 b hnl).mp hm
    have hbh := ne_of_mem_of_not_mem hmg hn
    have hhigh : b ∉ lows g := fun h' => hnl (mem_erase.mpr ⟨hbh, h'⟩)
    have hat : b ∈ highPart g w := mem_sdiff.mpr ⟨hmg, hhigh⟩
    rw [hs, mem_singleton] at hat
    exact hv hat
  refine ⟨T.keep hw.1 hwv, fun h' => ?_⟩
  have := h'.2.2
  rw [no, card_empty] at this
  omega

/-- In the three-high case a second collection proves that
the isolated high vertex also carries label zero. -/
theorem Hub.thirdEmpty (H : Hub a P g v) (R : Residual a P)
    (hw : distinguished a g w) (hwv : w ≠ v)
    (hb : Ordinary a g b) : a b = 0 := by
  have hbv : b ≠ v := by rintro rfl; exact hb.absent H.special
  have hbw : b ≠ w := by rintro rfl; exact hb.absent hw
  obtain ⟨i, hi, hpair⟩ := H.common R hb.high hbv
  obtain ⟨y, z, T⟩ := R.transfer H.peak hi
  have hz : z = v := by
    have hn := T.old
    rw [hpair, mem_insert, mem_singleton] at hn
    rcases hn with h | h
    · exact h
    subst z
    exact (hb.absent T.drop).elim
  subst z
  have hn : i ∉ g w := by
    intro he
    have hm := R.rules.symm H.peak.mem _ _ he
    simp [hpair, hwv, hbw.symm] at hm
  have hw' := T.isolate hw hwv (R.rules.symm H.peak.mem _ _ (H.onlySpecial R hw hwv)) hn
  by_contra hpos
  have hb' : Ordinary a y b := ⟨T.keep hb.high hbv, fun h' => hpos h'.2.1⟩
  exact hbw (R.unique T.peak hb' hw')

end EvenCotangentTop
