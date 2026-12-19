import CoordinateLaws.Rows

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

variable {α β : Type*} [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Project each row by f, and separately keep a full tuple label g.
The bound J permits bounded collisions in the full tuple column. -/
def line (q : ℝ) (f : α → ι) (g : α → β) (s t : Finset α) : ℝ :=
  ((1 - q) * entropy (counts f t) +
    q * (entropy (counts g t) - log s.card)) / (1 + q)

theorem line_compare {f : α → ι} {g : α → β} {s t : Finset α} {q : ℝ} (hq : 0 ≤ q)
    (ht : t.Nonempty) (hs : t ⊆ s) {J : ℕ} (hb : ∀ b, counts g s b ≤ J) :
    line q f g s t ≤ score q (counts f s) (counts f t) ∧
    score q (counts f s) (counts f t) ≤ line q f g s t + log J := by
  obtain ⟨hlo, hhi⟩ := subtable_entropy g ht hs hb
  have hp : 0 < 1 + q := by positivity
  rw [line, score, mass_counts, mass_counts]
  constructor
  · rw [div_le_div_iff_of_pos_right hp]
    linarith [mul_nonneg hq hlo]
  · rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith [mul_le_mul_of_nonneg_left hhi hq]

/-- The same collection of actual row subsets works for all orders.
One dyadic slice achieves the estimate at each finite order. -/
theorem row_extraction [Nonempty ι] {f : α → ι} {g : α → β}
    {s : Finset α} (hc : ∀ i, 0 < counts f s i)
    {J : ℕ} (hb : ∀ b, counts g s b ≤ J) {q : ℝ} (hq : 0 ≤ q) :
    (∀ t : Finset α, t.Nonempty → t ⊆ s → line q f g s t ≤
       log (∑ i, prob (counts f s) i ^ q) / (1 + q)) ∧
    ∃ t : Finset α, t.Nonempty ∧ t ⊆ s ∧
       log (∑ i, prob (counts f s) i ^ q) / (1 + q) ≤
         line q f g s t + log J + log (2 * ((Nat.log 2 s.card + 1 : ℕ) : ℝ)) := by
  rw [← pressure_eq hc]
  obtain ⟨hl, k, hd, _, hu⟩ := extract hc hq
  constructor
  · intro t ht hs
    exact (line_compare (f := f) hq ht hs hb).1.trans
      (hl _ (mass_counts_pos f ht) (counts_mono f hs))
  · let t := s.filter fun x => level (counts f s (f x)) = k
    have he : counts f t = slice (counts f s) k := counts_slice f s k
    have ht : t.Nonempty := by
      rw [← he, mass_counts] at hd
      apply card_pos.mp
      exact_mod_cast hd
    have hs : t ⊆ s := filter_subset _ _
    refine ⟨t, ht, hs, ?_⟩
    rw [← he, extractionError, bins, counts_sum] at hu
    exact hu.trans (add_le_add (line_compare (f := f) hq ht hs hb).2 le_rfl)

end CoordinateLaws
