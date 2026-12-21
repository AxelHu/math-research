import CircleLists.Gram

/-! A common label at coarser depths makes the Gram entry equal to the
single cutoff at the highest digit on which the two integers differ. -/
noncomputable section
open Finset
namespace CircleLists

variable {I : Type*}

theorem treeGram_entry (tag : ℕ → I → ℕ) (p : ℕ → ℝ) {n r : ℕ} (hr : r ≤ n)
    (i j : I) (ht : ∀ k < n, tag k i = tag k j ↔ r ≤ k) :
    treeGram tag p n i j = p r := by
  have he : (range n).filter (fun k => r ≤ k) = Ico r n := by
    ext k
    simp [and_comm]
  have hsum : (∑ k ∈ range n, (p k - p (k + 1)) * sameCell (tag k) i j)
      = ∑ k ∈ Ico r n, (p k - p (k+1)) := by
    rw [← he, sum_filter]
    refine sum_congr rfl fun k hk => ?_
    simp [sameCell, ht k (mem_range.mp hk)]
  rw [treeGram, hsum, sum_Ico_eq_sub _ hr, sum_range_sub', sum_range_sub']
  ring

theorem treeGram_all (tag : ℕ → I → ℕ) (p : ℕ → ℝ) (n : ℕ)
    (hp : ∀ k ≤ n, p k = 1) : treeGram tag p n = fun _ _ => 1 := by
  funext i j
  rw [treeGram, hp n le_rfl]
  have hz : ∑ k ∈ range n, (p k - p (k+1)) * sameCell (tag k) i j = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hb := mem_range.mp hk
    rw [hp k hb.le, hp (k+1) hb, sub_self, zero_mul]
  rw [hz, add_zero]

/-- Coarsening integer labels by repeated quotients. -/
def tagAt (u : I → ℕ) (b : ℕ) (k : ℕ) (i : I) : ℕ := u i / b ^ k

theorem coarser_eq {u : I → ℕ} {b k l : ℕ} (h : k ≤ l) {i j : I}
    (he : tagAt u b k i = tagAt u b k j) :
    tagAt u b l i = tagAt u b l j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold tagAt at *
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, he]

/-- Digit r-1 is the last disagreement exactly when the quotient labels
first agree at level r. No special case is needed for the root. -/
theorem block_entry (u : I → ℕ) (b n k : ℕ) (hk : k < n) (p : ℕ → ℝ)
    (i j : I) (hne : tagAt u b k i ≠ tagAt u b k j)
    (he : tagAt u b (k+1) i = tagAt u b (k+1) j) :
    treeGram (tagAt u b) p n i j = p (k+1) := by
  apply treeGram_entry _ _ hk i j
  intro l _
  refine ⟨fun heq => ?_, fun h => coarser_eq h he⟩
  exact Nat.lt_of_not_ge fun h => hne (coarser_eq h heq)
end CircleLists
