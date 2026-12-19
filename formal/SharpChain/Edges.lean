import SharpChain.EdgeBasic

noncomputable section

namespace SharpChain

/-- Integer rounding at the exceptional balanced sizes. -/
theorem rounded_edges {m E : ℕ} (r : ℕ)
    (hE : (E : ℝ) * (E - m) ≤ (m : ℝ) * m * (m - 1))
    (ht : m ≤ r)
    (hr : (m : ℝ) * m * (m - 1) < (r + 1 : ℝ) * (r + 1 - m)) :
    E ≤ r := by
  by_contra! h
  have h1 : (r : ℝ) + 1 ≤ E := by exact_mod_cast h
  have h2 : (m : ℝ) ≤ r := by exact_mod_cast ht
  have h3 : (r : ℝ) + 1 - m ≤ E - m := by linarith
  exact (not_lt_of_ge (le_trans
    (mul_le_mul h1 h3 (by linarith) (Nat.cast_nonneg E)) hE)) hr

/-- A uniform gap away from the order-four plane parameters. -/
theorem edge_gap {n m E : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    (hE : (E : ℝ) * (E - m) ≤ (m : ℝ) * n * (n - 1)) :
    57 * ((n : ℝ) - 1) * (m - 1) - 64 * (n - 1) ≤ 64 * ((n : ℝ) * m - E) ∨
      (n = 21 ∧ m = 21 ∧ E = 105) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  rcases lt_or_eq_of_le hm with h | h
  · exact Or.inl (edge_from_residual hn' hm' hE
      (residual_unbalanced hn' (by exact_mod_cast h)))
  subst n
  by_cases ha : m ≤ 16
  · exact Or.inl (edge_from_residual hn' hm' hE (residual_le_sixteen hn'
      (by exact_mod_cast ha)))
  by_cases hb : 24 ≤ m
  · exact Or.inl (edge_from_residual hn' hm' hE (residual_ge_twentyFour
      (by exact_mod_cast hb)))
  have cases : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst m
  · have hb := rounded_edges 77 hE (by decide) (by norm_num)
    have hc : (E : ℝ) ≤ 77 := by exact_mod_cast hb
    left
    norm_num
    linarith
  · have hb := rounded_edges 83 hE (by decide) (by norm_num)
    have hc : (E : ℝ) ≤ 83 := by exact_mod_cast hb
    left
    norm_num
    linarith
  · have hb := rounded_edges 90 hE (by decide) (by norm_num)
    have hc : (E : ℝ) ≤ 90 := by exact_mod_cast hb
    left
    norm_num
    linarith
  · have hb := rounded_edges 97 hE (by decide) (by norm_num)
    have hc : (E : ℝ) ≤ 97 := by exact_mod_cast hb
    left
    norm_num
    linarith
  · have hb := rounded_edges 105 hE (by decide) (by norm_num)
    by_cases he : E = 105
    · exact Or.inr ⟨rfl, rfl, he⟩
    have hb' : E ≤ 104 := by omega
    have hc : (E : ℝ) ≤ 104 := by exact_mod_cast hb'
    left
    norm_num
    linarith
  · have hb := rounded_edges 112 hE (by decide) (by norm_num)
    have hc : (E : ℝ) ≤ 112 := by exact_mod_cast hb
    left
    norm_num
    linarith
  · have hb := rounded_edges 119 hE (by decide) (by norm_num)
    have hc : (E : ℝ) ≤ 119 := by exact_mod_cast hb
    left
    norm_num
    linarith

/-- Both bounds used by the augmented comparison, with equality rigidity. -/
theorem edge_estimates {n m E : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    (hE : (E : ℝ) * (E - m) ≤ (m : ℝ) * n * (n - 1)) :
    3 * ((n : ℝ) - 1) * (m - 1) ≤ 4 * ((n : ℝ) * m - E) ∧
    89 * ((n : ℝ) - 1) * (m - 1) - 100 * (n - 1) ≤ 100 * ((n : ℝ) * m - E) ∧
    (89 * ((n : ℝ) - 1) * (m - 1) - 100 * (n - 1) = 100 * ((n : ℝ) * m - E) →
      n = 21 ∧ m = 21 ∧ E = 105) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨edge_basic hn' hm' hE, ?_⟩
  rcases edge_gap hn hm hE with h | ⟨rfl, rfl, rfl⟩
  · have hpos := mul_pos (by linarith : 0 < (n : ℝ) - 1)
      (by linarith : 0 < (m : ℝ) - 1)
    constructor
    · linarith only [h, hpos]
    · intro he
      exfalso
      linarith only [h, hpos, he]
  · norm_num

end SharpChain
