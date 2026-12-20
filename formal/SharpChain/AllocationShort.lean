import SharpChain.AllocationScore

/-! Short pieces of a joint allocation. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {α : Type*} [Lattice α] {a b : α} {r : α → ℕ} {w : α → ℝ}
    {S : Finset α} {k q : ℕ} {W : ℕ → ℕ}

theorem cover_two (H : Settings k q) (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b) (hd : r b - r a = 2)
    (hk : k ≤ W (r a+1)) (hl : (level S r (r a+1)).card ≤ W (r a+1)) :
    CoversScore S w W k q (r a) (r b) := by
  let l := (level S r (r a+1)).card
  let m := max k l
  have hl' : l ≤ S.card := Finset.card_le_card (show level S r (r a+1) ⊆ S from
    fun _ hx => (mem_level.mp hx).1)
  have hm : k ≤ m := le_max_left _ _
  have hn := H.large
  have hu : Allocation W k (r a) (r b) m (unitValue m) := by
    have hu' := Allocation.two (Allocation.empty (W := W) (k := k) (i := r a)) hm
      (max_le hk hl)
    rw [Nat.zero_add,zero_add,show r a+2 = r b by omega] at hu'
    exact hu'
  have he := span_two hr hs hd hw (show 1 ≤ m by omega) (le_max_right k l)
  refine ⟨m,unitValue m,hu,he,?_⟩
  rcases le_or_gt m S.card with h|h
  · exact score_mono he (le_add_of_nonneg_right
      (mul_nonneg (cost_nonneg q) (sub_nonneg.mpr (Nat.cast_le.mpr h))))
  have hm' : m = k := by unfold m at *; omega
  rw [hm']
  exact score_mono (span_two hr hs hd hw (le_max_left 1 S.card)
    (hl'.trans (le_max_right _ _))) (raise_to_min H (by omega))

theorem cover_three (H : Settings k q) (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hab : a ≤ b) (hs : ∀ x ∈ S, x ∈ Set.Icc a b) (hd : r b - r a = 3)
    (W : ℕ → ℕ) : CoversScore S w W k q (r a) (r b) := by
  have hu : Allocation W k (r a) (r b) 42 (200/189) := by
    have hu' := Allocation.three (Allocation.empty (W := W) (k := k) (i := r a))
    rw [Nat.zero_add,zero_add,show r a+3 = r b by omega] at hu'
    exact hu'
  have he := span_three hr hab hs hd hw
  refine ⟨42,200/189,hu,he,?_⟩
  rcases le_or_gt 42 S.card with h|h
  · exact score_mono he (le_add_of_nonneg_right
      (mul_nonneg (cost_nonneg q) (sub_nonneg.mpr (Nat.cast_le.mpr h))))
  refine score_mono (span_three_small hr hab hs hd hw h) ?_
  norm_num only [Nat.cast_ofNat]
  linarith only [H.small, mul_nonneg (cost_nonneg q) (Nat.cast_nonneg (α := ℝ) S.card)]

end SharpChain.Profile
