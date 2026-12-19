import LineArrangementCutoff.Adjacent

/-! Two adjacent low vertices may be attached to any prescribed remaining vertex. -/
open Finset

namespace LineArrangementCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Graph ι → Prop} {a : ι → ℕ} {g g' : Graph ι} {u v i h j k : ι}

structure Pair (g : Graph ι) (u v : ι) : Prop where
  first : u ∈ lows g
  second : v ∈ lows g
  edge : v ∈ g u

abbrev Rest (u v : ι) := {i // i ≠ u ∧ i ≠ v}

def cut (g : Graph ι) (u v : ι) : Graph (Rest u v) :=
  fun i => (g i.val).subtype (fun j => j ≠ u ∧ j ≠ v)

omit [Fintype ι] in
@[simp] theorem mem_cut {p q : Rest u v} : p ∈ cut g u v q ↔ p.val ∈ g q.val :=
  mem_subtype

omit [Fintype ι] in
theorem cut_iff :
    cut g u v = cut g' u v ↔
    ∀ i, i ≠ u → i ≠ v → ∀ j, j ≠ u → j ≠ v → (j ∈ g i ↔ j ∈ g' i) := by
  constructor
  · intro he x hxu hxv y hyu hyv
    let p : Rest u v := ⟨x, hxu, hxv⟩
    let q : Rest u v := ⟨y, hyu, hyv⟩
    have h : q ∈ cut g u v p ↔ q ∈ cut g' u v p := by rw [he]
    exact mem_cut.symm.trans (h.trans mem_cut)
  · intro he
    funext p
    ext q
    rw [mem_cut, mem_cut]
    exact he p.val p.property.1 p.property.2 q.val q.property.1 q.property.2

omit [Fintype ι] in
theorem cut_comm (he : cut g u v = cut g' u v) : cut g v u = cut g' v u :=
  cut_iff.mpr fun i hiv hiu j hjv hju => cut_iff.mp he i hiu hiv j hju hjv

omit [DecidableEq ι] in
theorem Pair.flip (p : Pair g u v) (hg : Valid a g) : Pair g v u :=
  ⟨p.second, p.first, hg.symm v u p.edge⟩

omit [DecidableEq ι] in
theorem Pair.ne (p : Pair g u v) (hg : Valid a g) : u ≠ v := by
  rintro rfl
  exact hg.loopless _ p.edge

omit [Fintype ι] in
theorem Exchange.cut_eq (m : Exchange g g' i h k) (v : ι) :
    cut g' i v = cut g i v := by
  apply cut_iff.mpr
  intro x hxi _ y hyi _
  by_cases hxh : x = h
  · subst x
    rw [m.at_target]
    simp [hyi]
  by_cases hxk : x = k
  · subst x
    rw [m.at_old]
    simp [hyi]
  rw [m.away x hxi hxh hxk]

/-- Replacing the external neighbor of the first vertex preserves the
other vertex's full neighborhood and the graph on the remaining set. -/
theorem Family.change (fam : Family a P) (hg : P g) (p : Pair g u v)
    (hu : h ≠ u) (hv : h ≠ v) :
    ∃ y, P y ∧ Pair y u v ∧ y u = {v, h} ∧ y v = g v ∧ cut y u v = cut g u v := by
  have hvu := (p.ne (fam.valid hg)).symm
  have hf := mem_lows.mp p.first
  have hs := mem_lows.mp p.second
  by_cases hh : h ∈ g u
  · refine ⟨g, hg, p, ?_, rfl, rfl⟩
    symm
    apply eq_of_subset_of_card_le (insert_subset p.edge (singleton_subset_iff.mpr hh))
    rw [card_pair hv.symm, hf]
  obtain ⟨y, k, hy, m⟩ := fam.swap hg p.first hu.symm hh
  have hkv : k ≠ v := by
    intro he
    subst k
    have he' := (fam.valid hy).lower v
    have huv := (fam.valid hg).symm v u p.edge
    rw [m.at_old, card_erase_of_mem huv, hs] at he'
    omega
  have hyu : y u = {v, h} := by
    have hcard : (y u).card = 2 := by
      have hn : h ∉ (g u).erase k := fun hm => hh (mem_of_mem_erase hm)
      rw [m.at_source, card_insert_of_notMem hn, card_erase_of_mem m.remove, hf]
    symm
    apply eq_of_subset_of_card_le
    · rw [m.at_source]
      apply insert_subset (mem_insert_of_mem (mem_erase.mpr ⟨hkv.symm, p.edge⟩))
      exact singleton_subset_iff.mpr (mem_insert_self _ _)
    rw [card_pair hv.symm, hcard]
  have hyv := m.away v hvu hv.symm hkv.symm
  refine ⟨y, hy, ⟨?_, ?_, ?_⟩, hyu, hyv, m.cut_eq v⟩
  · rw [mem_lows, hyu, card_pair hv.symm]
  · rw [mem_lows, hyv, hs]
  · rw [hyu]
    exact mem_insert_self _ _

def Reduced (P : Graph ι → Prop) (u v : ι) (r : Graph (Rest u v)) : Prop :=
  ∃ g, P g ∧ Pair g u v ∧ cut g u v = r

theorem Family.attach (fam : Family a P) {r : Graph (Rest u v)}
    (hr : Reduced P u v r) (w : Rest u v) :
    ∃ y, P y ∧ Pair y u v ∧ cut y u v = r ∧ y u = {v, w.val} ∧ y v = {u, w.val} := by
  obtain ⟨g, hg, p, hcut⟩ := hr
  obtain ⟨z, hz, q, hzu, _, hc⟩ := fam.change hg p w.property.1 w.property.2
  obtain ⟨y, hy, b, hyv, hyu, he⟩ :=
    fam.change hz (q.flip (fam.valid hz)) w.property.2 w.property.1
  exact ⟨y, hy, b.flip (fam.valid hy), (cut_comm he).trans (hc.trans hcut),
    hyu.trans hzu, hyv⟩

end LineArrangementCutoff
