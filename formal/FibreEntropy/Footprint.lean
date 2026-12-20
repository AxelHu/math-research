import FibreEntropy.Budget
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

/-!
# A union of anchored rectangles

For a given depth, charge only the extension beyond the previous rectangle.
This accounts for the lattice widths, including all integer roundings.
-/
namespace FibreEntropy
noncomputable section
open Stage

abbrev Sites := Finset (ℕ × ℕ)

def rect (a b : ℕ) : Sites := Finset.range a ×ˢ Finset.range b

def beyond (s : Sites) (k : ℕ) : Sites := s.filter (fun p => k ≤ p.2)

@[simp] theorem mem_rect {p : ℕ × ℕ} {a b : ℕ} :
    p ∈ rect a b ↔ p.1 < a ∧ p.2 < b := by
  simp [rect]

theorem beyond_card (a b k : ℕ) {s : Sites} (hs : ∀ p ∈ s, p.1 < a) :
    (beyond (rect a b ∪ s) k).card ≤ a * (b - k) + (beyond s b).card := by
  let fresh := Finset.range a ×ˢ Finset.Ico k b
  have hsub : beyond (rect a b ∪ s) k ⊆ fresh ∪ beyond s b := by
    intro p hp
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hp
    rcases Finset.mem_union.mp hm with hrect|htail
    · obtain ⟨h₁, h₂⟩ := mem_rect.mp hrect
      exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr h₁, Finset.mem_Ico.mpr ⟨hk, h₂⟩⟩)
    · by_cases h : p.2 < b
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (hs p htail), Finset.mem_Ico.mpr ⟨hk, h⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htail, le_of_not_gt h⟩)
  have hcard : fresh.card = a * (b - k) := by simp [fresh, Nat.card_Ico]
  exact (Finset.card_le_card hsub).trans (by
    rw [← hcard]
    exact Finset.card_union_le _ _)

variable {ι : Type*} [DecidableEq ι] {v : ι → ℕ} {w : ι → ℝ}
  {s : Finset ι} {d : ℕ} {base : ℝ} {l : List (Stage ι)}
  {width length : ℝ → ℕ}

def footprint (v : ι → ℕ) (w : ι → ℝ) (width length : ℝ → ℕ) :
    List (Stage ι) → Sites
  | [] => ∅
  | u :: tail =>
      rect (width (u.total w)) (length (u.ratio v w)) ∪
      footprint v w width length tail

theorem footprint_includes {u : Stage ι} (hu : u ∈ l) :
    rect (width (u.total w)) (length (u.ratio v w)) ⊆
      footprint v w width length l := by
  induction l with
  | nil => simp at hu
  | cons a l ih =>
    rw [footprint]
    rcases List.mem_cons.mp hu with rfl|h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

theorem Plan.first_coord (plan : Plan v w s d base l)
    (hw : ∀ i, 0 < w i) (hwid : Monotone width) :
    ∀ p ∈ footprint v w width length l, p.1 < width (∑ i ∈ s, w i) := by
  induction plan with
  | nil => simp [footprint]
  | @cons s d base x tail hd hx hv hb hnext ih =>
    intro p hp
    rw [footprint] at hp
    rcases Finset.mem_union.mp hp with hr|ht
    · exact (mem_rect.mp hr).1
    · refine (ih p ht).trans_le (hwid ?_)
      rw [← s.add_sum_erase w hx]
      exact le_add_of_nonneg_left (hw x).le

theorem second_coord {limit : ℕ}
    (hcap : ∀ u ∈ l, length (u.ratio v w) ≤ limit) :
    ∀ p ∈ footprint v w width length l, p.2 < limit := by
  induction l with
  | nil => simp [footprint]
  | cons u l ih =>
    intro p hp
    rw [footprint] at hp
    rcases Finset.mem_union.mp hp with hr|ht
    · exact (mem_rect.mp hr).2.trans_le (hcap _ List.mem_cons_self)
    · exact ih (fun z hz => hcap z (List.mem_cons_of_mem u hz)) _ ht

end
end FibreEntropy
