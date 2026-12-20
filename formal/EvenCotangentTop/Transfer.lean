import EvenCotangentTop.Collect

/-! Collecting at an original low vertex forces an exchange
between that target and a distinguished high vertex. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g y : Graph ι} {v w h : ι}

structure Transfer (a : ι → ℕ) (P : Graph ι → Prop) (g y : Graph ι) (h v : ι) : Prop where
  peak : Peak P y
  reach : Reach g y h
  old : v ∈ g h
  drop : distinguished a g v
  target : h ∉ lows y
  changed : lows y = insert v ((lows g).erase h)

namespace Residual

theorem transfer (R : Residual a P) (G : Peak P g) (hh : h ∈ lows g) :
    ∃ y v, Transfer a P g y h v := by
  obtain ⟨y, hy, s, all⟩ := R.collect G.mem h
  have hd : Disjoint (g h) ((lows g).erase h) :=
    disjoint_left.mpr fun _ hb hl => R.sep G.mem hh hb (mem_of_mem_erase hl)
  have hjoin := card_le_card (union_subset s.retained all)
  rw [card_union_of_disjoint hd, card_erase_of_mem hh, mem_lows.mp hh] at hjoin
  have hl := R.two_lows G.mem
  have hb := R.degree_le hy h
  rw [R.empty G.mem hh] at hb
  have he : (lows y).card = (lows g).card := by have := G.bound y hy; omega
  have Y := G.of_eq hy he
  have hhy : h ∉ lows y := by rw [mem_lows]; omega
  have hn : ¬ lows y ⊆ lows g := by
    intro hs
    exact hhy ((eq_of_subset_of_card_le hs he.ge).symm.subset hh)
  obtain ⟨v, hvy, hv⟩ := not_subset.mp hn
  have hva := R.empty hy hvy
  have hs : y v ⊆ insert h (highPart g v) := by
    intro j hj
    have hnl : j ∉ (lows g).erase h := fun h' => R.sep hy hvy hj (s.stable h')
    have hm := (s.fixed v hv j hnl).mp hj
    by_cases hjh : j = h
    · exact mem_insert.mpr (Or.inl hjh)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hm, fun hl' => hnl (mem_erase.mpr ⟨hjh, hl'⟩)⟩)
  have maxHigh := R.highBound G hv
  rw [hva] at maxHigh
  have hdis : h ∉ highPart g v := fun hh' => (mem_sdiff.mp hh').2 hh
  have hcount := card_le_card hs
  rw [card_insert_of_notMem hdis, mem_lows.mp hvy] at hcount
  have one : (highPart g v).card = 1 := by omega
  have hmem : h ∈ y v := by
    have heq := eq_of_subset_of_card_le hs (by
      rw [card_insert_of_notMem hdis, one, mem_lows.mp hvy])
    rw [heq]
    exact mem_insert_self _ _
  have hvh := (s.fixed v hv h (notMem_erase _ _)).mp hmem
  refine ⟨y, v, Y, s, R.rules.symm G.mem _ _ hvh, ⟨hv, hva, one⟩, hhy, ?_⟩
  have hsub : insert v ((lows g).erase h) ⊆ lows y := insert_subset hvy s.stable
  symm
  apply eq_of_subset_of_card_le hsub
  rw [card_insert_of_notMem (fun h' => hv (mem_of_mem_erase h')), card_erase_of_mem hh]
  omega

theorem touches (R : Residual a P) (G : Peak P g) (hh : h ∈ lows g) :
    ∃ v ∈ g h, distinguished a g v := by
  obtain ⟨_, v, T⟩ := R.transfer G hh
  exact ⟨v, T.old, T.drop⟩

end Residual

namespace Transfer

theorem keep (T : Transfer a P g y h v) (hw : w ∉ lows g) (hwv : w ≠ v) :
    w ∉ lows y := by
  rw [T.changed]
  exact fun hm => (mem_insert.mp hm).elim hwv (fun j => hw (mem_of_mem_erase j))

theorem forced (T : Transfer a P g y h v) (R : Residual a P) (hg : P g) (hh : h ∈ lows g)
    (hw : distinguished a g w) (hwv : w ≠ v) (hm : w ∈ g h) : v ∈ g w := by
  by_contra hn
  have hb := R.highBound T.peak (T.keep hw.1 hwv)
  have hs : insert h (highPart g w) ⊆ highPart y w := by
    intro b hj
    rcases mem_insert.mp hj with rfl | hbg
    · exact mem_sdiff.mpr ⟨(T.reach.fixed w hw.1 _ (notMem_erase _ _)).mpr
        (R.rules.symm hg _ _ hm), T.target⟩
    obtain ⟨he, hl⟩ := mem_sdiff.mp hbg
    have hne := ne_of_mem_of_not_mem he hn
    have hnl : b ∉ (lows g).erase h := fun h' => hl (mem_of_mem_erase h')
    exact mem_sdiff.mpr ⟨(T.reach.fixed w hw.1 b hnl).mpr he, T.keep hl hne⟩
  have hcount := card_le_card hs
  have hdis : h ∉ highPart g w := fun he => (mem_sdiff.mp he).2 hh
  rw [card_insert_of_notMem hdis, hw.2.2] at hcount
  rw [hw.2.1] at hb
  omega

end Transfer
end EvenCotangentTop
