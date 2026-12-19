import LineArrangementCutoff.Exchange

/-! Adjacent low vertices from a single target and a fixed set of low vertices. -/
open Finset

namespace LineArrangementCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Graph ι → Prop} {a : ι → ℕ} {g g' : Graph ι} {i h v : ι} {L : Finset ι}

/-- Only the target h may have stopped being low. Its neighborhood
must still meet the complement of the original set L. -/
structure FixedSet (a : ι → ℕ) (L : Finset ι) (h : ι) (g : Graph ι) : Prop where
  subset : lows g ⊆ L
  stable : ∀ ⦃j⦄, j ∈ L → j ≠ h → j ∈ lows g
  outside : ¬ g h ⊆ L
  confined : ∀ ⦃j⦄, j ∉ L → a j = 0 → g j ⊆ L

namespace FixedSet

theorem start (fam : Family a P) (sep : Separate P)
    (hg : P g) (hmax : ∀ y, P y → (lows y).card ≤ (lows g).card)
    (hh : h ∈ lows g) : FixedSet a (lows g) h g := by
  refine ⟨Subset.rfl, fun _ hj _ => hj, ?_, fun _ => fam.high_neighbors sep hg hmax⟩
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (g h).card by rw [mem_lows.mp hh]; decide)
  exact fun hs => sep hg hh hv (hs hv)

theorem available (s : FixedSet a L h g) (fam : Family a P) (sep : Separate P)
    (hg : P g) (ha : a h = 0) : ∃ i ∈ lows g, i ≠ h ∧ h ∉ g i := by
  by_cases hh : h ∈ lows g
  · have hn : ¬ lows g ⊆ {h} := by
      intro hs
      have hle := card_le_card hs
      rw [card_singleton] at hle
      have ht := (fam.valid hg).three_lows
      omega
    obtain ⟨i, hi, hn⟩ := not_subset.mp hn
    exact ⟨i, hi, fun he => hn (mem_singleton.mpr he), fun hm => sep hg hi hm hh⟩
  exact (fam.valid hg).missing ha hh fun hs => s.outside (hs.trans s.subset)

/-- If the vertex losing an edge became low, both of its remaining
neighbors would have to equal the target. -/
theorem step (s : FixedSet a L h g) (fam : Family a P) (sep : Separate P)
    (hg : P g) (hg' : P g') (hh : h ∈ L) (hi : i ∈ lows g)
    (hn : h ∉ g i) (m : Exchange g g' i h v) : FixedSet a L h g' := by
  have hvh : v ≠ h := ne_of_mem_of_not_mem m.remove hn
  have hv : v ∉ L := fun hx => sep hg hi m.remove (s.stable hx hvh)
  have hiL := s.subset hi
  have keep : ∀ ⦃j⦄, j ∈ L → j ≠ h → j ∈ lows g' :=
    fun _ hj hjh => m.preserve sep hg hi hn (s.stable hj hjh) hjh
  have high : v ∉ lows g' := by
    intro hl
    have he := (fam.valid hg').empty hl
    have hs : g' v ⊆ {h} := by
      intro j hj
      have hjl : j ∈ L := by
        rw [m.at_old] at hj
        exact s.confined hv he (mem_of_mem_erase hj)
      apply mem_singleton.mpr
      by_contra hjh
      exact sep hg' hl hj (keep hjl hjh)
    have hle := card_le_card hs
    rw [mem_lows.mp hl, card_singleton] at hle
    omega
  refine ⟨?_, keep, ?_, ?_⟩
  · intro j hj
    by_contra hout
    have hjv := ne_of_mem_of_not_mem hj high
    have hji := (ne_of_mem_of_not_mem hiL hout).symm
    have hjh := (ne_of_mem_of_not_mem hh hout).symm
    rw [mem_lows, m.away j hji hjh hjv] at hj
    exact hout (s.subset (mem_lows.mpr hj))
  · rw [m.at_target]
    exact fun hs => s.outside (fun j hj => hs (mem_insert_of_mem hj))
  · intro j hout he
    by_cases hjv : j = v
    · subst j
      rw [m.at_old]
      exact (erase_subset _ _).trans (s.confined hv he)
    have hji := (ne_of_mem_of_not_mem hiL hout).symm
    have hjh := (ne_of_mem_of_not_mem hh hout).symm
    rw [m.away j hji hjh hjv]
    exact s.confined hout he

end FixedSet

/-- The adjacency lemma does not need a parity assumption. -/
theorem Family.adjacent (fam : Family a P) :
    ∃ g, P g ∧ ∃ i ∈ lows g, ∃ v ∈ g i, v ∈ lows g := by
  by_contra hn
  have sep : Separate P := fun g hg i hi v hv hl => hn ⟨g, hg, i, hi, v, hv, hl⟩
  obtain ⟨g, hg, hmax⟩ := maximize P (fun y => (lows y).card) fam.nonempty
  obtain ⟨h, hh⟩ := card_pos.mp (show 0 < (lows g).card from
    lt_of_lt_of_le (by decide) (fam.valid hg).three_lows)
  let Q := fun y => P y ∧ FixedSet a (lows g) h y
  obtain ⟨y, ⟨hy, s⟩, hopt⟩ := maximize Q (fun z => (z h).card)
    ⟨g, hg, FixedSet.start fam sep hg hmax hh⟩
  obtain ⟨i, hi, hih, hn⟩ := s.available fam sep hy ((fam.valid hg).empty hh)
  obtain ⟨z, v, hz, m⟩ := fam.swap hy hi hih hn
  exact (not_lt_of_ge (hopt z ⟨hz, s.step fam sep hy hz hh hi hn m⟩))
    (m.grow (fam.valid hy) hn)

end LineArrangementCutoff
