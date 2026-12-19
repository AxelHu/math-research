import CoordinateLaws.Uniform

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

variable {α : Type*} [DecidableEq ι]

/- Any vector of smaller nonnegative multiplicities is the count
vector of an actual row subset for this marginal. -/
omit [Fintype ι] in
theorem one_fibre (f : α → ι) (s : Finset α) {d : ι → ℕ}
    (h : ∀ i, d i ≤ counts f s i) (i : ι) :
    ∃ t ⊆ s.filter (fun x => f x = i), t.card = d i :=
  exists_subset_card_eq (h i)

theorem realize_counts (f : α → ι) (s : Finset α) {d : ι → ℕ}
    (h : ∀ i, d i ≤ counts f s i) : ∃ t ⊆ s, counts f t = d := by
  classical
  choose r hr hcard using one_fibre f s h
  let t := univ.biUnion r
  have hs : t ⊆ s := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hr i hi)).1
  refine ⟨t, hs, ?_⟩
  funext i
  have he : t.filter (fun x => f x = i) = r i := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxt, hi⟩ := mem_filter.mp hx
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hxt
      have hij : i = j := hi.symm.trans (mem_filter.mp (hr j hj)).2
      rwa [hij]
    · intro hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hx⟩, (mem_filter.mp (hr i hx)).2⟩
  rw [counts, he, hcard]

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The Abel estimate for two actual columns: an observed marginal f
and a full tuple g with multiplicities at most J. -/
theorem sharp_row_extraction [Nonempty ι] {f : α → ι} {g : α → β}
    {s : Finset α} (hc : ∀ i, 0 < counts f s i)
    {J : ℕ} (hb : ∀ b, counts g s b ≤ J) {q : ℝ} (hq : 0 ≤ q) :
    (∀ t : Finset α, t.Nonempty → t ⊆ s → line q f g s t ≤
       log (∑ i, prob (counts f s) i ^ q) / (1 + q)) ∧
    ∃ t : Finset α, t.Nonempty ∧ t ⊆ s ∧
       log (∑ i, prob (counts f s) i ^ q) / (1 + q) ≤
         line q f g s t + log J + log (1 + q * log s.card) / (1 + q) := by
  refine ⟨(row_extraction hc hb hq).1, ?_⟩
  have hm : ∀ i, counts f s i ≤ s.card := fun _ => card_le_card (filter_subset _ _)
  obtain ⟨k, _, _, hd, hs, _, hu⟩ := extract_threshold hc hq hm
  obtain ⟨t, ht, he⟩ := realize_counts f s hs
  rw [← he, mass_counts] at hd
  have ht' : t.Nonempty := card_pos.mp (by exact_mod_cast hd)
  rw [← he, pressure_eq hc] at hu
  exact ⟨t, ht', ht, hu.trans (add_le_add
    (line_compare (f := f) hq ht' ht hb).2 le_rfl)⟩

end CoordinateLaws
