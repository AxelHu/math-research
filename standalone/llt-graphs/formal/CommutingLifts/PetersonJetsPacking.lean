module
public import CommutingLifts.PetersonJetsRemainders
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The uniform Bott estimate from gaps in a shifted strictly ordered list
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PetersonJets

open Finset
open scoped Classical

namespace Packing

/-- Absolute values of left entries on the wrong side of zero.
Use indices starting at zero. Transpose for the right entries. -/
def gap (row : ℕ → ℕ) (u i : ℕ) := row i - (u + i + 1)

/-- Same-sign inversions terminating strictly inside the gap. -/
def cross (row : ℕ → ℕ) (u : ℕ) (other : Finset ℕ) (i : ℕ) :=
  (other.filter (· < gap row u i)).card

variable {row : ℕ → ℕ} {s u : ℕ} {other : Finset ℕ}

structure Block (row : ℕ → ℕ) (s u : ℕ) (other : Finset ℕ) : Prop where
  decreasing : Antitone row
  wrong : ∀ i < s, u + i + 1 < row i
  positive : 0 ∉ other
  distinct : ∀ i < s, gap row u i ∉ other

theorem Block.falling (h : Block row s u other) {i j : ℕ}
    (hij : i < j) (hj : j < s) : gap row u j < gap row u i := by
  have := h.decreasing hij.le
  have := h.wrong j hj
  unfold gap
  omega

theorem Block.pack (h : Block row s u other) {i : ℕ} (hi : i < s) :
    cross row u other i + (s+u+1) ≤ row i := by
  let A := other.filter (· < gap row u i)
  let J := Ioo i s
  let B := J.image (gap row u)
  have hJ : StrictAntiOn (gap row u) (↑J : Set ℕ) := by
    intro a _ b hb hab
    exact h.falling hab (mem_Ioo.mp hb).2
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro n ha hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact h.distinct j (mem_Ioo.mp hj).2 (mem_filter.mp ha).1
  have hsub : A ∪ B ⊆ Ioo 0 (gap row u i) := by
    intro n hn
    rcases mem_union.mp hn with ha|hb
    · obtain ⟨hm, hn⟩ := mem_filter.mp ha
      exact mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun h0 => h.positive (h0 ▸ hm)), hn⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      obtain ⟨hij, hj⟩ := mem_Ioo.mp hj
      exact mem_Ioo.mpr ⟨Nat.sub_pos_of_lt (h.wrong j hj), h.falling hij hj⟩
  have hcard : B.card = s - i - 1 :=
    (card_image_of_injOn hJ.injOn).trans (Nat.card_Ioo _ _)
  have hf := card_le_card hsub
  rw [card_union_of_disjoint hAB, hcard, Nat.card_Ioo] at hf
  change A.card + _ ≤ _
  have hw := h.wrong i hi
  unfold gap at hf
  omega

theorem Block.total (h : Block row s u other) :
    (∑ i ∈ range s, cross row u other i) + s * (s+u+1) ≤
      ∑ i ∈ range s, row i := by
  have hs := sum_le_sum (s := range s) (fun i hi => h.pack (mem_range.mp hi))
  simpa [sum_add_distrib] using hs

def size (D : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℕ) (i : ℕ) :=
  (D.filter (fun a => p a = i)).card

theorem overlap (D : Finset (ℕ × ℕ)) (s t : ℕ) :
    (∑ i ∈ range s, size D Prod.fst i) + (∑ i ∈ range t, size D Prod.snd i) ≤
      D.card + s*t := by
  let A := D.filter (fun x => x.1 ∈ range s)
  let B := D.filter (fun x => x.2 ∈ range t)
  have hu : A ∪ B ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : A ∩ B ⊆ range s ×ˢ range t := by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
  unfold size
  rw [sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter]
  change A.card + B.card ≤ _
  rw [← card_union_add_card_inter]
  simpa using Nat.add_le_add (card_le_card hu) (card_le_card hi)

end Packing

end PetersonJets

end
end CommutingLifts
