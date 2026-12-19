import CoordinateLaws.Probability

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

variable {α : Type*} [DecidableEq ι]

/-- Rows are indexed. Equal tuple values are not identified. -/
def counts (f : α → ι) (s : Finset α) (i : ι) : ℕ :=
  (s.filter fun x => f x = i).card

theorem counts_sum (f : α → ι) (s : Finset α) : ∑ i, counts f s i = s.card := by
  simpa [counts] using sum_fiberwise s f (fun _ => (1 : ℕ))

theorem mass_counts (f : α → ι) (s : Finset α) : mass (counts f s) = (s.card : ℝ) := by
  rw [mass_eq_cast, counts_sum]

theorem mass_counts_pos (f : α → ι) {s : Finset α} (hs : s.Nonempty) :
    0 < mass (counts f s) := by
  rw [mass_counts]
  exact_mod_cast card_pos.mpr hs

omit [Fintype ι] in
theorem counts_mono (f : α → ι) {s t : Finset α} (h : s ⊆ t) (i : ι) :
    counts f s i ≤ counts f t i :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype ι] in
theorem filter_counts (f : α → ι) (s : Finset α) (p : ι → Prop) [DecidablePred p] :
    counts f (s.filter fun x => p (f x)) = fun i => if p i then counts f s i else 0 := by
  funext i
  by_cases hp : p i
  · rw [if_pos hp, counts, counts]
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hi⟩
      exact ⟨hx, hi⟩
    · rintro ⟨hx, hi⟩
      exact ⟨⟨hx, hi.symm ▸ hp⟩, hi⟩
  · rw [if_neg hp, counts, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h, he⟩ := mem_filter.mp hx
    exact hp (he ▸ (mem_filter.mp h).2)

omit [Fintype ι] in
theorem counts_slice (f : α → ι) (s : Finset α) (k : ℕ) :
    counts f (s.filter fun x => level (counts f s (f x)) = k) = slice (counts f s) k :=
  filter_counts f s (fun i => level (counts f s i) = k)

theorem subtable_entropy {β : Type*} [Fintype β] [DecidableEq β]
    (g : α → β) {s t : Finset α} (ht : t.Nonempty) (hs : t ⊆ s)
    {J : ℕ} (hb : ∀ j, counts g s j ≤ J) :
    0 ≤ log t.card - entropy (counts g t) ∧
      log t.card - entropy (counts g t) ≤ log J := by
  have hm := mass_counts_pos g ht
  have hh : 0 ≤ meanLog (counts g t) ∧ meanLog (counts g t) ≤ log J := by
    apply meanLog_between hm
    intro j hj
    have hj' : (1 : ℝ) ≤ counts g t j := by exact_mod_cast hj
    exact ⟨log_nonneg hj', log_le_log (by linarith)
      (by exact_mod_cast (counts_mono g hs j).trans (hb j))⟩
  rw [entropy, mass_counts, sub_sub_cancel]
  exact hh

end CoordinateLaws
