import LineArrangementCutoff.Cut

/-! The smaller support family satisfies the original exchange axioms. -/
open Finset

namespace LineArrangementCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Graph ι → Prop} {a : ι → ℕ} {g : Graph ι} {u v : ι}

theorem Family.avoid (fam : Family a P) (hn : 3 ≤ Fintype.card (Rest u v))
    {r : Graph (Rest u v)} (hr : Reduced P u v r) (i : Rest u v) :
    ∃ g, P g ∧ Pair g u v ∧ cut g u v = r ∧ (g i.val).card = (r i).card ∧
      u ∉ g i.val ∧ v ∉ g i.val := by
  have ht : 1 < (univ : Finset (Rest u v)).card := by rw [card_univ]; omega
  obtain ⟨w, _, hwi⟩ := exists_mem_ne ht i
  obtain ⟨y, hy, b, hc, hu, hv⟩ := fam.attach hr w
  have hiy := fam.valid hy
  refine ⟨y, hy, b, hc, ?_, ?_, ?_⟩
  · rw [degree_cut hiy hu hv i, hc, if_neg hwi.symm, add_zero]
  · intro h
    have hm := hiy.symm _ _ h
    rw [hu] at hm
    exact (mem_insert.mp hm).elim i.property.2
      (fun he => hwi (Subtype.ext (mem_singleton.mp he).symm))
  · intro h
    have hm := hiy.symm _ _ h
    rw [hv] at hm
    exact (mem_insert.mp hm).elim i.property.1
      (fun he => hwi (Subtype.ext (mem_singleton.mp he).symm))

theorem Family.reduced_valid (fam : Family a P) (hn : 3 ≤ Fintype.card (Rest u v))
    {r : Graph (Rest u v)} (hr : Reduced P u v r) :
    Valid (labels a u v) r := by
  have hne : 0 < (univ : Finset (Rest u v)).card := by rw [card_univ]; omega
  obtain ⟨w, _⟩ := card_pos.mp hne
  obtain ⟨y, hy, p, hc, hu, hv⟩ := fam.attach hr w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← hc, mem_cut]
    exact (fam.valid hy).loopless i.val
  · intro i j
    rw [← hc, mem_cut, mem_cut]
    exact (fam.valid hy).symm i.val j.val
  · intro i
    obtain ⟨z, hz, _, _, hd, _, _⟩ := fam.avoid hn hr i
    rw [← hd]
    exact (fam.valid hz).lower i.val
  · intro i hi
    obtain ⟨z, hz, _, _, hd, _, _⟩ := fam.avoid hn hr i
    rw [← hd]
    exact (fam.valid hz).positive i.val hi
  · rw [← hc]
    exact total_cut (fam.valid hy) p hu hv

theorem Family.reduce (fam : Family a P) (hn : 3 ≤ Fintype.card (Rest u v))
    (hg : P g) (p : Pair g u v) : Family (labels a u v) (Reduced P u v) := by
  refine ⟨⟨cut g u v, g, hg, p, rfl⟩, fun hr => fam.reduced_valid hn hr, ?_⟩
  intro r i h hr hi hih hmiss
  obtain ⟨y, hy, b, hc, hd, hu, hv⟩ := fam.avoid hn hr i
  have hi' : i.val ∈ lows y := mem_lows.mpr (hd.trans (mem_lows.mp hi))
  have hih' : i.val ≠ h.val := fun he => hih (Subtype.ext he)
  rw [← hc, mem_cut] at hmiss
  obtain ⟨z, k, hz, m⟩ := fam.swap hy hi' hih' hmiss
  have hku := ne_of_mem_of_not_mem m.remove hu
  have hkv := ne_of_mem_of_not_mem m.remove hv
  let k' : Rest u v := ⟨k, hku, hkv⟩
  have hzu := m.away u i.property.1.symm h.property.1.symm hku.symm
  have hzv := m.away v i.property.2.symm h.property.2.symm hkv.symm
  have bp : Pair z u v := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_lows, hzu]; exact mem_lows.mp b.first
    · rw [mem_lows, hzv]; exact mem_lows.mp b.second
    · rw [hzu]; exact b.edge
  refine ⟨cut z u v, k', ⟨z, hz, bp, rfl⟩, ?_⟩
  rw [← hc]
  exact m.restrict

end LineArrangementCutoff
