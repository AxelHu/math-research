import SharpChain.Sharp
import Mathlib.Data.Fintype.Basic

noncomputable section

namespace SharpChain

namespace Sample

open scoped Classical
variable {α : Type*} {N : ℕ}

/-- The empirical counts before division by N. -/
def counts (u : Fin N → α) (x : α) : ℝ := ∑ i, cell (u i = x)

def seen (u : Fin N → α) : Finset α := Finset.univ.image u

theorem counts_nonneg (u : Fin N → α) (x : α) : 0 ≤ counts u x := by
  apply Finset.sum_nonneg
  intro i _
  unfold cell
  split <;> norm_num

theorem sum_counts (u : Fin N → α) (f : α → ℝ) :
    ∑ x ∈ seen u, counts u x * f x = ∑ i, f (u i) := by
  simp only [counts, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : u i ∈ seen u := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  simp only [cell, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, if_pos hi]

theorem counts_total (u : Fin N → α) : ∑ x ∈ seen u, counts u x = (N : ℝ) := by
  simpa using sum_counts u (fun _ => 1)

theorem counts_diagonal (u : Fin N → α) :
    ∑ x ∈ seen u, counts u x ^ 2 = ∑ i, ∑ j, cell (u i = u j) := by
  simp only [pow_two, sum_counts]
  unfold counts
  rw [Finset.sum_comm]

variable [PartialOrder α]

def cmp (x y : α) : ℝ := cell (¬ y ≤ x ∧ ¬ x ≤ y)

theorem cmp_swap (x y : α) : cmp x y = cmp y x := by
  simp only [cmp, and_comm]

theorem cmp_self (x : α) : cmp x x = 0 := by simp [cmp, cell]

theorem counts_cross (u : Fin N → α) :
    crossMass (seen u) (seen u) (counts u) = ∑ i, ∑ j, cmp (u i) (u j) := by
  rw [crossMass_eq]
  calc
    _ = ∑ x ∈ seen u, counts u x * (∑ y ∈ seen u, counts u y * cmp x y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      unfold pairTerm cmp cell
      split <;> simp
    _ = _ := by simp only [sum_counts]

theorem card_chain [OrderTop α] {r : α → ℕ} (hr : StrictMono r)
    {C : Finset α} (hc : LinearSet C) : C.card ≤ r ⊤ + 1 := by
  have hinj : Set.InjOn r C := by
    intro x hx y hy he
    by_contra h
    rcases hc hx hy with h'|h'
    · exact (hr (lt_of_le_of_ne h' h)).ne he
    · exact (hr (lt_of_le_of_ne h' (Ne.symm h))).ne he.symm
  have hs : C.image r ⊆ Finset.range (r ⊤ + 1) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hr.monotone le_top))
  rw [← Finset.card_image_of_injOn hinj]
  simpa using Finset.card_le_card hs

end Sample

end SharpChain
