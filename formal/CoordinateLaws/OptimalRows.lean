import CoordinateLaws.OptimalLoss

/-! Transfer to actual subsets of rows. The second label may have
multiplicity J. Its loss is exactly the mean log multiplicity times
q/(1+q), which gives a zero correction for an injective row label. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
variable {f : α → ι} {g : α → β} {s t : Finset α}

theorem row_difference (q : ℝ) (f : α → ι) (g : α → β) (s t : Finset α) :
    score q (counts f s) (counts f t) - line q f g s t =
      q / (1 + q) * meanLog (counts g t) := by
  simp only [score, line, entropy, mass_counts]
  ring

theorem row_bounds {J : ℕ} (hb : ∀ b, counts g s b ≤ J)
    {q : ℝ} (hq : 0 ≤ q) (f : α → ι) (ht : t.Nonempty) (hs : t ⊆ s) :
    line q f g s t ≤ score q (counts f s) (counts f t) ∧
    score q (counts f s) (counts f t) ≤ line q f g s t + q / (1 + q) * log J := by
  have hh := subtable_entropy g ht hs hb
  rw [entropy, mass_counts, sub_sub_cancel] at hh
  have hq' : 0 ≤ q / (1 + q) := by positivity
  have he := row_difference q f g s t
  constructor
  · linarith only [he, mul_nonneg hq' hh.1]
  · linarith only [he, mul_le_mul_of_nonneg_left hh.2 hq']

theorem optimal_rows [Nonempty ι] {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ i, 0 < counts f s i) {J : ℕ} (hb : ∀ b, counts g s b ≤ J) :
    ∃ k ∈ levels (counts f s), ∃ t : Finset α, t.Nonempty ∧ t ⊆ s ∧
      counts f t = candidate q (counts f s) k ∧
      Maximizes q (counts f s) (counts f t) ∧
      (∀ u : Finset α, u.Nonempty → u ⊆ s →
        line q f g s u ≤ score q (counts f s) (counts f t)) ∧
      score q (counts f s) (counts f t) ≤ line q f g s t + q / (1 + q) * log J := by
  obtain ⟨k, hk, hd⟩ := finite_maximum hq hc
  obtain ⟨t, ts, he⟩ := realize_counts f s hd.1.1
  rw [← he] at hd
  have ht : t.Nonempty := by
    have hpos := hd.1.2
    rw [mass_counts] at hpos
    exact card_pos.mp (Nat.cast_pos.mp hpos)
  refine ⟨k, hk, t, ht, ts, he, hd, ?_, (row_bounds hb hq f ht ts).2⟩
  intro u hu us
  exact (row_bounds hb hq f hu us).1.trans
    (hd.2 _ ⟨counts_mono f us, mass_counts_pos f hu⟩)

theorem exact_rows [Nonempty ι] {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ i, 0 < counts f s i) (hb : ∀ b, counts g s b ≤ 1) :
    ∃ k ∈ levels (counts f s), ∃ t : Finset α, t.Nonempty ∧ t ⊆ s ∧
      counts f t = candidate q (counts f s) k ∧
      (∀ u : Finset α, u.Nonempty → u ⊆ s → line q f g s u ≤ line q f g s t) ∧
      pressure q (counts f s) - line q f g s t =
        log ((∑ i, (counts f s i : ℝ) ^ q) / value q (counts f t)) / (1 + q) := by
  obtain ⟨k, hk, t, ht, ts, he, _, hu, hd⟩ := optimal_rows hq hc hb
  simp only [Nat.cast_one, log_one, mul_zero, add_zero] at hd
  refine ⟨k, hk, t, ht, ts, he, fun u h hs => (hu u h hs).trans hd, ?_⟩
  rw [le_antisymm (hu t ht ts) hd]
  exact loss_formula hc q _

end CoordinateLaws.Optimal
