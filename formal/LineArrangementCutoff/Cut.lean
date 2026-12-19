import LineArrangementCutoff.Pair

/-! Degree identities and exchange after deleting an adjacent pair. -/
open Finset

namespace LineArrangementCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Graph ι → Prop} {a : ι → ℕ} {g g' : Graph ι} {u v : ι}

omit [Fintype ι] in
theorem cut_card (g : Graph ι) (i : Rest u v) :
    (cut g u v i).card + (g i.val ∩ {u, v}).card = (g i.val).card := by
  have hf : ((g i.val).filter (fun j => j ≠ u ∧ j ≠ v)) = g i.val \ {u, v} := by
    ext j
    simp
  rw [cut, card_subtype, hf]
  exact card_sdiff_add_card_inter _ _

theorem rest_card (h : u ≠ v) : Fintype.card (Rest u v) + 2 = Fintype.card ι := by
  have hf : (univ.filter (fun j => j ≠ u ∧ j ≠ v)) = univ \ {u, v} := by
    ext j
    simp
  unfold Rest
  rw [Fintype.card_subtype, hf, card_sdiff_of_subset (subset_univ _), card_pair h,
    card_univ]
  have hle := card_le_card (subset_univ ({u, v} : Finset ι))
  rw [card_pair h, card_univ] at hle
  omega

theorem rest_sum (h : u ≠ v) (f : ι → ℤ) :
    (∑ i : Rest u v, f i.val) + (f u + f v) = ∑ i, f i := by
  have hf : ∀ i, i ∈ (univ \ {u, v} : Finset ι) ↔ (i ≠ u ∧ i ≠ v) := by
    intro i
    simp
  have hs := sum_sdiff (f := f) (subset_univ ({u, v} : Finset ι))
  rw [sum_pair h, sum_subtype _ hf f] at hs
  exact hs

/-- When both edges lead to w, precisely w loses two neighbors. -/
theorem degree_cut (hg : Valid a g) {w : Rest u v}
    (hu : g u = {v, w.val}) (hv : g v = {u, w.val}) (i : Rest u v) :
    (g i.val).card = (cut g u v i).card + if i = w then 2 else 0 := by
  have hnu : u ≠ v := by
    rintro rfl
    exact hg.loopless _ (by rw [hu]; exact mem_insert_self _ _)
  have h₁ : u ∈ g i.val ↔ i = w := by
    rw [show u ∈ g i.val ↔ i.val ∈ g u from ⟨hg.symm _ _, hg.symm _ _⟩, hu]
    simp [i.property.2, Subtype.ext_iff]
  have h₂ : v ∈ g i.val ↔ i = w := by
    rw [show v ∈ g i.val ↔ i.val ∈ g v from ⟨hg.symm _ _, hg.symm _ _⟩, hv]
    simp [i.property.1, Subtype.ext_iff]
  rw [← cut_card g i]
  congr 1
  split
  next h =>
    rw [inter_eq_right.mpr (insert_subset (h₁.mpr h)
      (singleton_subset_iff.mpr (h₂.mpr h))), card_pair hnu]
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj, he⟩ := mem_inter.mp hj
    rcases mem_insert.mp he with rfl | hvj
    · exact h (h₁.mp hj)
    · rw [mem_singleton.mp hvj] at hj
      exact h (h₂.mp hj)

def labels (a : ι → ℕ) (u v : ι) (i : Rest u v) : ℕ := a i.val

theorem total_cut (hg : Valid a g) (p : Pair g u v) {w : Rest u v}
    (hu : g u = {v, w.val}) (hv : g v = {u, w.val}) :
    (∑ i : Rest u v, ((cut g u v i).card - 2 * (labels a u v i : ℤ))) =
    3 * (Fintype.card (Rest u v) : ℤ) - 3 := by
  let f : ι → ℤ := fun j => (g j).card - 2 * (a j : ℤ)
  have h := rest_sum (p.ne hg) f
  have hu' : f u = 2 := by simp [f, mem_lows.mp p.first, hg.empty p.first]
  have hv' : f v = 2 := by simp [f, mem_lows.mp p.second, hg.empty p.second]
  have ht : (∑ i, f i) = 3 * (Fintype.card ι : ℤ) - 3 := hg.total
  have eq (i : Rest u v) :
      f i.val = ((cut g u v i).card - 2 * (labels a u v i : ℤ)) +
        if i = w then 2 else 0 := by
    dsimp only [f, labels]
    rw [degree_cut hg hu hv i]
    split <;> omega
  rw [hu', hv', ht] at h
  simp_rw [eq] at h
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)] at h
  have hc := rest_card (p.ne hg)
  omega

omit [Fintype ι] in
theorem Exchange.restrict {i h k : Rest u v} (m : Exchange g g' i.val h.val k.val) :
    Exchange (cut g u v) (cut g' u v) i h k := by
  refine ⟨mem_cut.mpr m.remove, ?_, ?_, ?_, ?_⟩
  · ext j
    simp only [mem_cut, m.at_source, mem_insert, mem_erase, Subtype.ext_iff, ne_eq]
  · ext j
    simp only [mem_cut, m.at_target, mem_insert, Subtype.ext_iff]
  · ext j
    simp only [mem_cut, m.at_old, mem_erase, Subtype.ext_iff, ne_eq]
  intro j hji hjh hjk
  have he := m.away j.val (fun hx => hji (Subtype.ext hx))
    (fun hx => hjh (Subtype.ext hx)) (fun hx => hjk (Subtype.ext hx))
  ext z
  rw [mem_cut, he, mem_cut]

end LineArrangementCutoff
