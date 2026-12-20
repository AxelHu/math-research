import EvenCotangentTop.Ordinary

/-! Classification of the residual graphs in Proposition 5.
All possible counterexamples have either two universal centers,
or the exceptional eight-line pattern. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

structure Twin (a : ι → ℕ) (g : Graph ι) (v w : ι) : Prop where
  empty : a v = 0
  positive : 0 < a w
  universal : ∀ i, i ≠ v → i ∈ g v
  universal' : ∀ i, i ≠ w → i ∈ g w
  tight : (g w).card = 3 + 2 * a w

/-- Label 0 is v, label 1 is w, and label 2 is b in the paper.
The two low neighbors of w and three of b partition the low set. -/
structure Eight (g : Graph ι) (v w b : ι) : Prop where
  diff : v ≠ w ∧ b ≠ v ∧ b ≠ w
  high : v ∉ lows g ∧ w ∉ lows g ∧ b ∉ lows g
  centers : g v = insert w (lows g)
  side : g w = insert v (g w ∩ lows g)
  sideCount : (g w ∩ lows g).card = 2
  isolated : g b ⊆ lows g
  otherCount : (g b).card = 3
  leaf : ∀ i ∈ lows g, g i = {v, w} ∨ g i = {v, b}
  all : ∀ i, i ∉ lows g → i = v ∨ i = w ∨ i = b

variable {a : ι → ℕ} {P : Graph ι → Prop} {g : Graph ι} {v w b : ι}

namespace Hub

theorem twins (H : Hub a P g v) (R : Residual a P)
    (hn : 6 ≤ Fintype.card ι) (hw : w ∉ lows g) (hwv : w ≠ v)
    (hall : ∀ i, i ∉ lows g → i = v ∨ i = w) : Twin a g v w := by
  have hfull (i : ι) (hi : i ∉ lows g) : ∀ j, j ≠ i → j ∈ g i := by
    have ht : ∀ j ∈ lows g, i ∈ g j := by
      intro j hj
      have hs : g j ⊆ {v, w} := by
        intro k hk
        simpa only [mem_insert, mem_singleton] using hall k (R.sep H.peak.mem hj hk)
      have he := eq_of_subset_of_card_le hs (by simp [mem_lows.mp hj, hwv.symm])
      rw [he, mem_insert, mem_singleton]
      exact hall i hi
    intro j hji
    by_cases hj : j ∈ lows g
    · exact R.rules.symm H.peak.mem _ _ (ht j hj)
    have hwv' : w ∈ g v := by
      obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (highPart g v).card by rw [H.special.2.2]; decide)
      obtain ⟨he, hl⟩ := mem_sdiff.mp hk
      rcases hall k hl with rfl | rfl
      · exact (R.rules.loopless H.peak.mem _ he).elim
      exact he
    rcases hall i hi with rfl | rfl <;> rcases hall j hj with rfl | rfl
    · exact (hji rfl).elim
    · exact hwv'
    · exact R.rules.symm H.peak.mem _ _ hwv'
    exact (hji rfl).elim
  have hs : univ.erase w ⊆ g w := fun j hj => hfull w hw j (mem_erase.mp hj).1
  have hh := card_le_card hs
  rw [card_erase_of_mem (mem_univ w), card_univ] at hh
  have tight := H.tight R hw hwv
  exact ⟨H.special.2.1, by omega, hfull v H.special.1, hfull w hw, tight⟩

theorem pattern (H : Hub a P g v) (R : Residual a P)
    (hw : w ∉ lows g) (hwv : w ≠ v) (hvw : w ∈ g v)
    (hb : b ∉ lows g) (hbv : b ≠ v) (hbw : b ≠ w) :
    (∀ i, a i = 0) ∧ Eight g v w b := by
  have vs := high_single H.special hw hvw
  have other (i : ι) (hi : i ∉ lows g) (hiv : i ≠ v) (hiw : i ≠ w) :
      Ordinary a g i := by
    refine ⟨hi, fun hs => ?_⟩
    have hm : i ∈ highPart g v := mem_sdiff.mpr ⟨H.onlySpecial R hs hiv, hi⟩
    rw [vs, mem_singleton] at hm
    exact hiw hm
  have B := other b hb hbv hbw
  have W : distinguished a g w := by
    by_contra h
    exact hbw (H.unique R B ⟨hw, h⟩)
  have hall : ∀ i, i ∉ lows g → i = v ∨ i = w ∨ i = b := by
    intro i hi
    by_cases hiv : i = v
    · exact Or.inl hiv
    by_cases hiw : i = w
    · exact Or.inr (Or.inl hiw)
    exact Or.inr (Or.inr (H.unique R (other i hi hiv hiw) B))
  have ws := high_single W H.special.1 (R.rules.symm H.peak.mem _ _ hvw)
  have ha : ∀ i, a i = 0 := by
    intro i
    by_cases hi : i ∈ lows g
    · exact R.empty H.peak.mem hi
    rcases hall i hi with rfl | rfl | rfl
    · exact H.special.2.1
    · exact W.2.1
    exact H.thirdEmpty R W hwv B
  refine ⟨ha, ⟨hwv.symm, hbv, hbw⟩, ⟨H.special.1, hw, hb⟩, ?_, ?_, ?_, ?_, ?_, ?_, hall⟩
  · have he := sdiff_union_inter (g v) (lows g)
    rw [inter_eq_right.mpr H.covers, ← show highPart g v = g v \ lows g from rfl, vs,
      singleton_union] at he
    exact he.symm
  · have he := sdiff_union_inter (g w) (lows g)
    rw [← show highPart g w = g w \ lows g from rfl, ws, singleton_union] at he
    exact he.symm
  · have he := card_inter_add_card_sdiff (g w) (lows g)
    have hd := H.tight R hw hwv
    rw [ha] at hd
    have hone := W.2.2
    unfold highPart at hone
    omega
  · intro i hi
    by_contra h
    rcases hall i h with h' | h' | h'
    · rw [h'] at hi
      have hm : b ∈ highPart g v := mem_sdiff.mpr ⟨R.rules.symm H.peak.mem _ _ hi, hb⟩
      rw [vs, mem_singleton] at hm
      exact hbw hm
    · rw [h'] at hi
      have hm : b ∈ highPart g w := mem_sdiff.mpr ⟨R.rules.symm H.peak.mem _ _ hi, hb⟩
      rw [ws, mem_singleton] at hm
      exact hbv hm
    rw [h'] at hi
    exact R.rules.loopless H.peak.mem _ hi
  · rw [H.tight R hb hbv, ha]
  intro i hi
  have hv := R.rules.symm H.peak.mem _ _ (H.covers hi)
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((g i).erase v).card by
    rw [card_erase_of_mem hv, mem_lows.mp hi]; decide)
  obtain ⟨hjv, hjg⟩ := mem_erase.mp hj
  have pair := low_pair hi hv hjg hjv.symm
  rcases hall j (R.sep H.peak.mem hi hjg) with h | h | h
  · exact (hjv h).elim
  · exact Or.inl (by rwa [h] at pair)
  exact Or.inr (by rwa [h] at pair)

end Hub

theorem Residual.classify (R : Residual a P) (hn : 6 ≤ Fintype.card ι) :
    (∃ g v w, P g ∧ Twin a g v w) ∨
    ((∀ i, a i = 0) ∧ ∃ g v w b, P g ∧ Eight g v w b) := by
  obtain ⟨y, Y⟩ := R.peak
  obtain ⟨v, hv⟩ := R.findSpecial Y
  obtain ⟨g, H, _, _⟩ := R.makeHub Y hv
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (highPart g v).card by rw [H.special.2.2]; decide)
  obtain ⟨hvw, hhigh⟩ := mem_sdiff.mp hw
  have hwv := ne_of_mem_of_not_mem hvw (R.rules.loopless H.peak.mem v)
  by_cases hall : ∀ i, i ∉ lows g → i = v ∨ i = w
  · exact Or.inl ⟨g, v, w, H.peak.mem, H.twins R hn hhigh hwv hall⟩
  obtain ⟨b, hb, hbv, hbw⟩ := show ∃ b, b ∉ lows g ∧ b ≠ v ∧ b ≠ w by
    by_contra! no
    exact hall fun i hi => or_iff_not_imp_left.mpr (no i hi)
  obtain ⟨ha, hp⟩ := H.pattern R hhigh hwv hvw hb hbv hbw
  exact Or.inr ⟨ha, g, v, w, b, H.peak.mem, hp⟩

end EvenCotangentTop
