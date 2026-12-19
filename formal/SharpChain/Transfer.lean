import SharpChain.Penalty

noncomputable section

namespace SharpChain

namespace Sample

open scoped Classical

variable {α : Type*} [PartialOrder α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} {N : ℕ}

/-- A weighted combination of incomparability and collision counts. -/
def jointCost (A k : ℝ) (x y : α) : ℝ :=
  A * cmp x y + k * cell (x = y)

theorem sample_lower (hr : RectRank r) (hd : 2 ≤ r ⊤)
    {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hn : (N : ℝ) = k^2)
    {a : α → ℝ} {D : ℝ} (hD : ∀ S : Finset α, ∑ z ∈ S, a z ^ 2 ≤ D)
    (chain : ∀ C : Finset α, LinearSet C → m ≤ 1 - ∑ z ∈ C, a z)
    (u : Fin N → α) :
    (N : ℝ)^2*m^2 - k*N*m^2*(r ⊤ + 1) - k*(N : ℝ)^2*D ≤
      (∑ i, ∑ j, jointCost (Path.sharp (r ⊤)) k (u i) (u j)) +
         ∑ i, (-2*k*N) * a (u i) := by
  obtain ⟨C, hCS, hC, _, hb⟩ := sharp_chain hr hd (seen u) (counts_nonneg u)
  have hc : (C.card : ℝ) ≤ (r ⊤ : ℝ) + 1 := by exact_mod_cast card_chain hr.strict hC
  have hcost := compare_cost hCS hc hk hn (hD (seen u)) (counts_total u) hm (chain C hC)
  refine hcost.trans ?_
  rw [sum_counts, counts_diagonal]
  simp only [jointCost, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← counts_cross]
  exact add_le_add (add_le_add hb le_rfl) le_rfl

end Sample

end SharpChain
