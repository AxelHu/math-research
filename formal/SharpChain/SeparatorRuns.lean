import SharpChain.SeparatorBudget

/-! Only the first two blocks are needed to expose a separator. -/

namespace SharpChain.Separation

variable {d i : ℕ} {h x : ℕ → ℝ}

theorem Near.excess_nonneg (H : Near d h x) (hi : i ≤ d) (hs : x i ≤ small) :
    0 ≤ excess d h x i := by
  suffices hl : ∀ n j : ℕ, j+n = d → x j ≤ small → 0 ≤ excess d h x j by
    exact hl (d-i) i (by omega) hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j he hj
    by_cases hn : n = 0
    · have hjd : j = d := by omega
      subst j
      simp [excess, trail, allowance, H.right]
    have hjd : j < d := by omega
    rcases H.next_small hjd with h1 | ⟨h2,h2'⟩ | ⟨h3,h3'⟩
    · have hn1 := ih (n-1) (by omega) (j+1) (by omega) h1
      linarith only [H.one hjd hj h1, hn1]
    · have hn2 := ih (n-2) (by omega) (j+2) (by omega) h2'
      exact (add_nonneg (single_nonneg _ _) hn2).trans (H.two h2 hj h2')
    · have hn3 := ih (n-3) (by omega) (j+3) (by omega) h3'
      have hn' := add_nonneg (double_nonneg (x (j+1))) (double_nonneg (x (j+2)))
      exact (add_nonneg hn' hn3).trans (H.three h3 hj h3').1

theorem Near.first_small (H : Near d h x) : x 0 ≤ small := by
  rw [H.left]
  norm_num [small]

theorem Near.start (H : Near d h x) : excess d h x 0 ≤ 1/1600 := by
  have hs : total h x 0 = 0 := by simp [total]
  have hn : d%2 ≠ 0 := by rw [H.odd]; decide
  unfold excess trail allowance
  rw [hs, Nat.sub_zero, if_neg hn, H.left]
  linarith only [H.close]

theorem Near.run (H : Near d h x) (hi : i < d) (hs : x i ≤ small)
    (he : excess d h x i ≤ 1/1600) :
    (i+2 ≤ d ∧ x (i+2) ≤ small ∧ excess d h x (i+2) ≤ 1/1600 ∧
      singlePenalty (h (i+1)) (x (i+1)) ≤ 1/1600) ∨
    (i+3 ≤ d ∧ x (i+3) ≤ small ∧ excess d h x (i+3) ≤ 1/1600 ∧
      (d-i)%2 = 1 ∧ doublePenalty (x (i+1)) ≤ 1/1600 ∧
      doublePenalty (x (i+2)) ≤ 1/1600) := by
  rcases H.next_small hi with h1 | ⟨h2,h2'⟩ | ⟨h3,h3'⟩
  · linarith only [he, H.one hi hs h1, H.excess_nonneg hi h1]
  · have hb := (H.two h2 hs h2').trans he
    exact Or.inl ⟨h2,h2', (le_add_of_nonneg_left (single_nonneg _ _)).trans hb,
      (le_add_of_nonneg_right (H.excess_nonneg h2 h2')).trans hb⟩
  have hb := H.three h3 hs h3'
  have hne : (d-i)%2 ≠ 0 := by
    intro hz
    linarith only [H.excess_nonneg h3 h3', he, hb.2 hz]
  have hn := H.excess_nonneg h3 h3'
  have hx1 := double_nonneg (x (i+1))
  have hx2 := double_nonneg (x (i+2))
  refine Or.inr ⟨h3, h3', ?_, by omega, ?_, ?_⟩ <;>
    linarith only [hb.1,he,hn,hx1,hx2]

end SharpChain.Separation
