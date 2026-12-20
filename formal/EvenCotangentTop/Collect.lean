import EvenCotangentTop.Residual

/-! A vertex may collect every original low vertex other than itself.
Keep both the old high graph and the original edges at the target. -/
open Finset LineArrangementCutoff PlaneDiagonals

namespace EvenCotangentTop

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {g y z : Graph ι} {i v w h : ι}

structure Reach (g y : Graph ι) (h : ι) : Prop where
  stable : (lows g).erase h ⊆ lows y
  retained : g h ⊆ y h
  fixed : ∀ u ∉ lows g, ∀ b ∉ (lows g).erase h, b ∈ y u ↔ b ∈ g u

theorem Reach.start (g : Graph ι) (h : ι) : Reach g g h :=
  ⟨erase_subset _ _, Subset.rfl, fun _ _ _ _ => Iff.rfl⟩

theorem Reach.step (s : Reach g y h) (R : Residual a P) (hy : P y)
    (hi : i ∈ (lows g).erase h) (hn : h ∉ y i) (m : Exchange y z i h v) :
    Reach g z h := by
  refine ⟨fun _ hj => m.preserve R.sep hy (s.stable hi) hn (s.stable hj)
    (mem_erase.mp hj).1, ?_, ?_⟩
  · rw [m.at_target]
    exact s.retained.trans (subset_insert _ _)
  intro u hu b hb
  rw [← s.fixed _ hu _ hb]
  have hbi := (ne_of_mem_of_not_mem hi hb).symm
  by_cases he : u = h
  · rw [he, m.at_target]
    simp [hbi]
  by_cases hv : u = v
  · rw [hv, m.at_old]
    simp [hbi]
  rw [m.away u (ne_of_mem_of_not_mem (mem_of_mem_erase hi) hu).symm he hv]

namespace Residual

theorem collect (R : Residual a P) (hg : P g) (h : ι) :
    ∃ y, P y ∧ Reach g y h ∧ (lows g).erase h ⊆ y h := by
  let Q := fun y => P y ∧ Reach g y h
  obtain ⟨y, ⟨hy, s⟩, hmax⟩ := maximize Q (fun z => (z h).card)
    ⟨g, hg, Reach.start g h⟩
  refine ⟨y, hy, s, ?_⟩
  intro i hi
  by_contra hn
  have hn' : h ∉ y i := fun hm => hn (R.rules.symm hy h i hm)
  obtain ⟨z, v, hz, m⟩ := R.swap hy (s.stable hi) (mem_erase.mp hi).1 hn'
  exact (not_lt.mpr (hmax z ⟨hz, s.step R hy hi hn' m⟩)) (R.improve hy hn' m)

/-- At a high target, collection can be carried out without ever
changing the low set or the edges between high vertices. -/
theorem center (R : Residual a P) (G : Peak P g) (hv : v ∉ lows g) :
    ∃ y, Peak P y ∧ lows y = lows g ∧ lows y ⊆ y v ∧
      ∀ w ∉ lows g, highPart y w = highPart g w := by
  obtain ⟨y, hy, s, all⟩ := R.collect G.mem v
  have hl := s.stable
  rw [erase_eq_of_notMem hv] at hl all
  have he := (eq_of_subset_of_card_le hl (G.bound y hy)).symm
  refine ⟨y, G.of_eq hy (congrArg Finset.card he), he, by rw [he]; exact all, ?_⟩
  intro w hw
  unfold highPart
  rw [he]
  ext b
  rw [mem_sdiff, mem_sdiff]
  by_cases hb : b ∈ lows g
  · simp [hb]
  have hn : b ∉ (lows g).erase v := fun h' => hb (mem_of_mem_erase h')
  rw [s.fixed w hw b hn]

theorem highBound (R : Residual a P) (G : Peak P g) (hv : v ∉ lows g) :
    (highPart g v).card ≤ 1 + 2 * a v := by
  obtain ⟨y, Y, _, all, fixed⟩ := R.center G hv
  rw [← fixed v hv, highPart, card_sdiff_of_subset all]
  have := R.degree_le Y.mem v
  omega

theorem twoNeighbors (R : Residual a P) (G : Peak P g) (hv : v ∉ lows g) :
    2 ≤ (g v ∩ lows g).card := by
  have hs := R.highBound G hv
  have hd := R.high G.mem hv
  have he := card_inter_add_card_sdiff (g v) (lows g)
  unfold highPart at hs
  omega

end Residual
end EvenCotangentTop
