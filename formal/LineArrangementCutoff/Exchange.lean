import LineArrangementCutoff.Graph

/-! Extremal graphs in a family with no adjacent low vertices. -/
open Finset

namespace LineArrangementCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Graph ι → Prop} {a : ι → ℕ} {g g' : Graph ι} {i h v : ι}

/-- The hypothesis to be contradicted in the adjacency lemma. -/
def Separate (P : Graph ι → Prop) : Prop :=
  ∀ ⦃g⦄, P g → ∀ ⦃i⦄, i ∈ lows g → ∀ ⦃v⦄, v ∈ g i → v ∉ lows g

theorem maximize (Q : Graph ι → Prop) (f : Graph ι → ℕ) (h : ∃ g, Q g) :
    ∃ g, Q g ∧ ∀ y, Q y → f y ≤ f g := by
  classical
  obtain ⟨g, hg⟩ := h
  let s := univ.filter Q
  have hs : s.Nonempty := ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  obtain ⟨y, hy, hmax⟩ := exists_max_image s f hs
  exact ⟨y, (mem_filter.mp hy).2, fun z hz => hmax z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩

namespace Exchange

theorem grow (m : Exchange g g' i h v) (hg : Valid a g) (hn : h ∉ g i) :
    (g h).card < (g' h).card := by
  have hh : i ∉ g h := fun he => hn (hg.symm i h he)
  rw [m.at_target, card_insert_of_notMem hh]
  omega

theorem preserve (m : Exchange g g' i h v) (sep : Separate P) (hg : P g)
    (hi : i ∈ lows g) (hn : h ∉ g i) {j : ι} (hj : j ∈ lows g) (hjh : j ≠ h) :
    j ∈ lows g' := by
  by_cases hji : j = i
  · subst j
    have ha : h ∉ (g i).erase v := fun hm => hn (mem_of_mem_erase hm)
    rw [mem_lows, m.at_source, card_insert_of_notMem ha, card_erase_of_mem m.remove]
    rw [mem_lows] at hi
    omega
  have hjv := ne_of_mem_of_not_mem hj (sep hg hi m.remove)
  rw [mem_lows, m.away j hji hjh hjv]
  exact mem_lows.mp hj

end Exchange

/-- Fix a graph with as many low vertices as possible. Every empty
high vertex has only low neighbors. Otherwise maximize its degree
while keeping that low set and one offending neighbor. -/
theorem Family.high_neighbors (fam : Family a P) (sep : Separate P)
    (hg : P g) (hmax : ∀ y, P y → (lows y).card ≤ (lows g).card)
    (hh : h ∉ lows g) (ha : a h = 0) : g h ⊆ lows g := by
  intro j hj
  by_contra hjl
  let Q : Graph ι → Prop := fun y => P y ∧ lows y = lows g ∧ j ∈ y h
  obtain ⟨y, ⟨hy, hl, hjy⟩, hopt⟩ :=
    maximize Q (fun z => (z h).card) ⟨g, hg, rfl, hj⟩
  have ho : ¬ y h ⊆ lows y := by rw [hl]; exact fun hs => hjl (hs hjy)
  have hhy : h ∉ lows y := by rwa [hl]
  obtain ⟨i, hi, hih, hn⟩ := (fam.valid hy).missing ha hhy ho
  obtain ⟨z, v, hz, m⟩ := fam.swap hy hi hih hn
  have hsub : lows y ⊆ lows z :=
    fun _ hu => m.preserve sep hy hi hn hu (ne_of_mem_of_not_mem hu hhy)
  have hle : (lows z).card ≤ (lows y).card := by rw [hl]; exact hmax z hz
  have heq := eq_of_subset_of_card_le hsub hle
  have hjz : j ∈ z h := by rw [m.at_target]; exact mem_insert_of_mem hjy
  exact (not_lt_of_ge (hopt z ⟨hz, heq.symm.trans hl, hjz⟩))
    (m.grow (fam.valid hy) hn)

end LineArrangementCutoff
