import ReflectedPins.Ledger

/-! A row can be moved to the final centre with the same total deficit. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def shift (b u : ℕ) := 2*(b-u)

namespace Rows

variable {n u b k : ℕ} {p q E : ℝ} (R : Rows n p q E)

def moved (b u k : ℕ) :=
  if u ≤ b ∧ shift b u ≤ k then max (R.α (k-shift b u)-R.c b k) 0 else 0

def column (b k : ℕ) := ∑ u ∈ R.S, R.moved b u k

def stations (b k : ℕ) := R.S.filter fun u => u ≤ b ∧ shift b u ≤ k

theorem moved_pos (b u k : ℕ) : 0 ≤ R.moved b u k := by
  unfold moved
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem column_pos (b k : ℕ) : 0 ≤ R.column b k :=
  sum_nonneg fun u _ => R.moved_pos _ u _

theorem move_cost (hu : u ∈ R.S) (b : ℕ) : (∑ k ∈ range b, R.moved b u k) ≤ E := by
  by_cases h : u ≤ b
  · let s := (range b).filter fun k => shift b u ≤ k
    have hi : Set.InjOn (fun k => k-shift b u) (s : Set ℕ) := by
      intro i hi' j hj' he
      have h₁ := (mem_filter.mp hi').2
      have h₂ := (mem_filter.mp hj').2
      dsimp only at he
      omega
    have hm (k : ℕ) (hk : k ∈ s) : k-shift b u ∈ range u := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
      have h₃ := mem_range.mp h₁
      unfold shift at h₂ ⊢
      apply mem_range.mpr
      omega
    have hh : (∑ k ∈ range b, R.moved b u k) =
        ∑ k ∈ s, R.defect u (k-shift b u) := by
      unfold s
      rw [sum_filter]
      apply sum_congr rfl
      intro k hk
      by_cases hd : shift b u ≤ k
      · rw [moved,if_pos ⟨h,hd⟩,if_pos hd,defect,c,c]
        have he : 2*u-(k-shift b u) = 2*b-k := by unfold shift at *;omega
        rw [he]
      · rw [moved,if_neg (fun h' => hd h'.2),if_neg hd]
    rw [hh]
    exact (inject_sum _ (R.defect u) (fun _ _ => le_max_right _ _) hm hi).trans
      (R.cost_prefix hu le_rfl)
  · simp only [moved,h,false_and,if_false,sum_const_zero]
    exact R.pos.le

theorem card_le : R.S.card ≤ n := by
  have hs : R.S ⊆ range n := fun _ h => mem_range.mpr (R.support_limit h)
  exact (card_le_card hs).trans_eq (card_range n)

theorem columns (b : ℕ) : (∑ k ∈ range b, R.column b k) ≤ n*E := by
  unfold column
  rw [sum_comm]
  have hh := sum_le_sum (s:=R.S) fun u hu => R.move_cost hu b
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr R.card_le) R.pos.le)

theorem one_column (b k : ℕ) :
    (∑ u ∈ R.stations b k, R.moved b u k) ≤ R.column b k :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => R.moved_pos _ _ _)

end Rows

end ReflectedPins
