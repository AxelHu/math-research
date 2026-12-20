import EvenCotangentTop.Transfer

/-! A distinguished center has one high neighbor and meets every low.
It spends the entire excess budget, fixing all other high degrees. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g y : Graph ι} {v w h z i b : ι}

structure Hub (a : ι → ℕ) (P : Graph ι → Prop) (g : Graph ι) (v : ι) : Prop where
  peak : Peak P g
  special : distinguished a g v
  covers : lows g ⊆ g v

structure Ordinary (a : ι → ℕ) (g : Graph ι) (v : ι) : Prop where
  high : v ∉ lows g
  absent : ¬ distinguished a g v

theorem low_pair (hi : i ∈ lows g) (hv : v ∈ g i) (hw : w ∈ g i)
    (hvw : v ≠ w) : g i = {v, w} := by
  have hs : ({v, w} : Finset ι) ⊆ g i := insert_subset hv (singleton_subset_iff.mpr hw)
  exact (eq_of_subset_of_card_le hs (by simp [mem_lows.mp hi, hvw])).symm

theorem high_single (hs : distinguished a g v) (hw : w ∉ lows g) (hm : w ∈ g v) :
    highPart g v = {w} := by
  have hn : w ∈ highPart g v := mem_sdiff.mpr ⟨hm, hw⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hn) (by simp [hs.2.2])).symm

namespace Residual

theorem findSpecial (R : Residual a P) (G : Peak P g) :
    ∃ v, distinguished a g v := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (lows g).card by have := R.two_lows G.mem; omega)
  obtain ⟨v, _, h⟩ := R.touches G hi
  exact ⟨v, h⟩

theorem adjacent (R : Residual a P) (G : Peak P g) (hi : i ∈ lows g)
    (hv : distinguished a g v) (hw : distinguished a g w)
    (hiv : v ∈ g i) (hiw : w ∈ g i) (hvw : v ≠ w) : w ∈ g v := by
  obtain ⟨y, b, T⟩ := R.transfer G hi
  have hb := T.old
  rw [low_pair hi hiv hiw hvw, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact R.rules.symm G.mem _ _ (T.forced R G.mem hi hw hvw.symm hiw)
  exact T.forced R G.mem hi hv hvw hiv

theorem neighbor (R : Residual a P) (G : Peak P g) (hw : w ∉ lows g) :
    ∃ i ∈ lows g, w ∈ g i := by
  have hc := R.twoNeighbors G hw
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (g w ∩ lows g).card by omega)
  exact ⟨i, (mem_inter.mp hi).2, R.rules.symm G.mem _ _ (mem_inter.mp hi).1⟩

theorem makeHub (R : Residual a P) (G : Peak P g) (hv : distinguished a g v) :
    ∃ y, Hub a P y v ∧ lows y = lows g ∧
      ∀ w ∉ lows g, highPart y w = highPart g w := by
  obtain ⟨y, Y, he, all, fixed⟩ := R.center G hv.1
  exact ⟨y, ⟨Y, by simpa only [distinguished, he, fixed v hv.1] using hv, all⟩, he, fixed⟩

theorem highPart_stable (R : Residual a P) (G : Peak P g) (hy : P y)
    (hi : i ∈ lows g) (hn : h ∉ g i) (m : Exchange g y i h v)
    (hh : h ∉ lows g) (hw : w ∉ lows g) : highPart y w = highPart g w := by
  unfold highPart
  rw [R.sameLows G hy hi hn m hh]
  ext k
  rw [mem_sdiff, mem_sdiff]
  by_cases hk : k ∈ lows g
  · simp [hk]
  have hne := (ne_of_mem_of_not_mem hi hk).symm
  by_cases hwh : w = h
  · rw [hwh, m.at_target]
    simp [hne]
  by_cases hwv : w = v
  · rw [hwv, m.at_old]
    simp [hne]
  rw [m.away w (ne_of_mem_of_not_mem hi hw).symm hwh hwv]

end Residual

namespace Hub

theorem full_degree (H : Hub a P g v) : (g v).card = (lows g).card + 1 := by
  have he := H.special.2.2
  unfold highPart at he
  rw [card_sdiff_of_subset H.covers] at he
  omega

theorem tight (H : Hub a P g v) (R : Residual a P)
    (hw : w ∉ lows g) (hwv : w ≠ v) : (g w).card = 3 + 2 * a w := by
  have hsub := sum_le_sum_of_subset_of_nonneg (f := excess a g)
    (subset_univ ({w, v} : Finset ι)) (fun i _ _ => R.nonneg H.peak.mem i)
  rw [R.budget H.peak.mem, sum_insert (by simp [hwv]), sum_singleton] at hsub
  unfold excess degree at hsub
  rw [if_neg hw, if_neg H.special.1, H.special.2.1, H.full_degree] at hsub
  have hh := R.high H.peak.mem hw
  omega

theorem common (H : Hub a P g v) (R : Residual a P) (hw : w ∉ lows g)
    (hwv : w ≠ v) : ∃ i ∈ lows g, g i = {v, w} := by
  obtain ⟨i, hi, hw'⟩ := R.neighbor H.peak hw
  exact ⟨i, hi, low_pair hi (R.rules.symm H.peak.mem _ _ (H.covers hi)) hw' hwv.symm⟩

theorem onlySpecial (H : Hub a P g v) (R : Residual a P) (hw : distinguished a g w)
    (hwv : w ≠ v) : w ∈ g v := by
  obtain ⟨i, hi, hpair⟩ := H.common R hw.1 hwv
  exact R.adjacent H.peak hi H.special hw (by simp [hpair]) (by simp [hpair]) hwv.symm

end Hub
end EvenCotangentTop
