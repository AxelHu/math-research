import CoordinateLaws.RowExtraction

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

variable {α β : Type*} [DecidableEq ι] [Fintype β] [DecidableEq β]

def limitLine (f : α → ι) (g : α → β) (s t : Finset α) : ℝ :=
  entropy (counts g t) - log s.card - entropy (counts f t)

theorem constant_entropy {f : α → ι} {s : Finset α} {j : ι}
    (hj : 0 < counts f s j) : entropy (counts f (s.filter fun x => f x = j)) = 0 := by
  let t := s.filter fun x => f x = j
  have ht : t.Nonempty := card_pos.mp hj
  have ht' : t.card = counts f s j := rfl
  have h : ∀ i, 0 < counts f t i →
      log t.card ≤ log (counts f t i) ∧ log (counts f t i) ≤ log t.card := by
    intro i hi
    have he : counts f t = fun i => if i = j then counts f s i else 0 :=
      filter_counts f s (fun i => i = j)
    rw [he] at hi ⊢
    by_cases hi' : i = j
    · simp [hi', ht']
    · simp [hi'] at hi
  obtain ⟨hl, hu⟩ := meanLog_between (mass_counts_pos f ht) h
  change entropy (counts f t) = 0
  rw [entropy, mass_counts, le_antisymm hu hl, sub_self]

theorem row_infinity [Nonempty ι] {f : α → ι} {g : α → β} {s : Finset α}
    (hc : ∀ i, 0 < counts f s i) {J : ℕ} (hb : ∀ b, counts g s b ≤ J) :
    ∃ j, (∀ i, counts f s i ≤ counts f s j) ∧
      (∀ t : Finset α, t.Nonempty → t ⊆ s →
        limitLine f g s t ≤ log (prob (counts f s) j)) ∧
      ∃ t : Finset α, t.Nonempty ∧ t ⊆ s ∧
        log (prob (counts f s) j) ≤ limitLine f g s t + log J := by
  obtain ⟨j, hj, hl, _⟩ := extract_infinity hc
  refine ⟨j, hj, ?_, ?_⟩
  · intro t ht hs
    have hu := hl _ (mass_counts_pos f ht) (counts_mono f hs)
    have h := (subtable_entropy g ht hs hb).1
    rw [scoreInfinity, mass_counts, mass_counts] at hu
    rw [limitLine, prob, mass_counts]
    linarith
  · let t := s.filter fun x => f x = j
    have ht : t.Nonempty := card_pos.mp (hc j)
    have ht' : t.card = counts f s j := rfl
    have hs : t ⊆ s := filter_subset _ _
    have hm := mass_pos (hc j)
    have hp : 0 < (counts f s j : ℝ) := by exact_mod_cast hc j
    refine ⟨t, ht, hs, ?_⟩
    have he : entropy (counts f t) = 0 := constant_entropy (hc j)
    have hh := (subtable_entropy g ht hs hb).2
    rw [ht'] at hh
    rw [prob, log_div hp.ne' hm.ne', mass_counts, limitLine, he]
    linarith

end CoordinateLaws
