import LineArrangementCutoff.AllPairs

/-! A common test graph for the whole family. -/
open Finset

namespace LineArrangementCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Graph ι → Prop} {a : ι → ℕ} {g z : Graph ι} {c u v : ι}

/-- With one universal vertex and every other vertex of degree two,
the edges other than the spokes are a perfect matching of the leaves. -/
structure Matched (g : Graph ι) (c : ι) : Prop where
  loopless : ∀ i, i ∉ g i
  symm : ∀ i j, i ∈ g j → j ∈ g i
  center : ∀ i, i ≠ c → c ∈ g i
  leaf : ∀ i, i ≠ c → (g i).card = 2

namespace Matched

omit [Fintype ι] in
theorem neighbors (s : Matched g c) (hu : u ≠ c) (hv : v ≠ c) (he : v ∈ g u) :
    g u = {v, c} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr (s.center u hu)))
  rw [card_pair hv, s.leaf u hu]

theorem edge (s : Matched g c) (hn : 3 ≤ Fintype.card ι) :
    ∃ u v, u ≠ v ∧ c ≠ u ∧ c ≠ v ∧ g u = {v, c} ∧ g v = {u, c} := by
  have ht : 1 < (univ : Finset ι).card := by rw [card_univ]; omega
  obtain ⟨u, _, hu⟩ := exists_mem_ne ht c
  have h : 1 < (g u).card := by rw [s.leaf u hu]; decide
  obtain ⟨v, he, hv⟩ := exists_mem_ne h c
  have huv := (ne_of_mem_of_not_mem he (s.loopless u)).symm
  exact ⟨u, v, huv, hu.symm, hv.symm, s.neighbors hu hv he,
    s.neighbors hv hu (s.symm v u he)⟩

omit [Fintype ι] in
theorem smaller (s : Matched g c) (h₁ : c ≠ u) (h₂ : c ≠ v)
    (hu : g u = {v, c}) (hv : g v = {u, c}) :
    Matched (cut g u v) ⟨c, h₁, h₂⟩ := by
  refine ⟨fun i hi => s.loopless i.val (mem_cut.mp hi),
    fun i j hij => mem_cut.mpr (s.symm _ _ (mem_cut.mp hij)), ?_, ?_⟩
  · intro i hi
    exact mem_cut.mpr (s.center _ (fun he => hi (Subtype.ext he)))
  intro i hi
  have hic : i.val ≠ c := fun he => hi (Subtype.ext he)
  have hno : g i.val ∩ {u, v} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hm, hj⟩ := mem_inter.mp hj
    have hx := s.symm _ _ hm
    rcases mem_insert.mp hj with rfl | he
    · rw [hu] at hx
      simp [i.property.2, hic] at hx
    · rw [mem_singleton.mp he, hv] at hx
      simp [i.property.1, hic] at hx
  have hd := cut_card g i
  rw [hno, card_empty, add_zero, s.leaf i.val hic] at hd
  exact hd

theorem rebuild (s : Matched g c) (hz : Valid a z) (hu : z u = g u) (hv : z v = g v)
    (hr : cut z u v = cut g u v) : z = g := by
  funext i
  by_cases hi : i = u
  · subst i; exact hu
  by_cases hj : i = v
  · subst i; exact hv
  ext j
  by_cases hju : j = u
  · subst j
    rw [show u ∈ z i ↔ i ∈ z u from ⟨hz.symm _ _, hz.symm _ _⟩, hu]
    exact ⟨s.symm _ _, s.symm _ _⟩
  by_cases hjv : j = v
  · subst j
    rw [show v ∈ z i ↔ i ∈ z v from ⟨hz.symm _ _, hz.symm _ _⟩, hv]
    exact ⟨s.symm _ _, s.symm _ _⟩
  exact cut_iff.mp hr i hi hj j hju hjv

end Matched

theorem Family.matched (fam : Family a P) (n : ℕ) (hn : Fintype.card ι = 2 * n + 3)
    (s : Matched g c) : P g := by
  induction n generalizing ι with
  | zero =>
    obtain ⟨z, hz⟩ := fam.nonempty
    have he : z = g := by
      funext i
      rw [(fam.valid hz).triangle hn]
      symm
      have hs : g i ⊆ univ.erase i := fun j hj =>
        mem_erase.mpr ⟨ne_of_mem_of_not_mem hj (s.loopless i), mem_univ _⟩
      by_cases hi : i = c
      · subst i
        exact Subset.antisymm hs fun j hj => s.symm _ _ (s.center j (mem_erase.mp hj).1)
      apply eq_of_subset_of_card_le hs
      rw [card_erase_of_mem (mem_univ _), card_univ, hn, s.leaf i hi]
    exact he ▸ hz
  | succ n ih =>
    obtain ⟨u, v, huv, h₁, h₂, hu, hv⟩ := s.edge (by omega)
    obtain ⟨z, hz, b⟩ := fam.all_pairs (n + 1) hn huv
    have hc := rest_card huv
    have hsize : 3 ≤ Fintype.card (Rest u v) := by omega
    have hnum : Fintype.card (Rest u v) = 2 * n + 3 := by omega
    have hr := ih (fam.reduce hsize hz b) hnum (s.smaller h₁ h₂ hu hv)
    obtain ⟨y, hy, _, hcut, hyu, hyv⟩ := fam.attach hr ⟨c, h₁, h₂⟩
    have he := s.rebuild (fam.valid hy) (hyu.trans hu.symm) (hyv.trans hv.symm) hcut
    exact he ▸ hy

/-- The support theorem for odd orders at least three. -/
theorem Family.support (fam : Family a P) (n : ℕ) (hn : Fintype.card ι = 2 * n + 3) :
    (∀ i, a i = 0) ∧ (∀ g c, Matched g c → P g) :=
  ⟨fam.labels_zero n hn, fun _ _ s => fam.matched n hn s⟩

end LineArrangementCutoff
