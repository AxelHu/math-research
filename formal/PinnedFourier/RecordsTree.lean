import Mathlib.Tactic

/-! Projection probabilities on a finite subdivision. A node label can
include its level. The probability of a child is computed from its number
of terminal descendants, allowing empty branches. -/

open Finset
noncomputable section

namespace PinnedFourier.Records

structure Tree (α V β : Type*) where
  kids : α → Finset α
  bin : V → α → α → β

namespace Tree

variable {α V β : Type*} (T : Tree α V β) [DecidableEq α]

/-- Descendants at exactly the prescribed remaining depth. -/
def leaves : ℕ → α → Finset α
  | 0, a => {a}
  | k+1, a => (T.kids a).biUnion (leaves k)

/-- Different children of one node have disjoint descendants at each depth. -/
def Separated : Prop :=
  ∀ k a, (T.kids a : Set α).PairwiseDisjoint (T.leaves k)

def count (k : ℕ) (a : α) : ℝ := (T.leaves k a).card

theorem count_nonneg (k : ℕ) (a : α) : 0 ≤ T.count k a := by
  unfold count
  positivity

theorem count_pos {k : ℕ} {a x : α} (hx : x ∈ T.leaves k a) : 0 < T.count k a := by
  unfold count
  exact_mod_cast card_pos.mpr ⟨x,hx⟩

theorem count_succ (ht : T.Separated) (k : ℕ) (a : α) :
    T.count (k+1) a = ∑ b ∈ T.kids a, T.count k b := by
  simp only [count,leaves,card_biUnion (ht k a),Nat.cast_sum]

theorem sub_leaves {k : ℕ} {a b : α} (hb : b ∈ T.kids a) :
    T.leaves k b ⊆ T.leaves (k+1) a := by
  intro x hx
  rw [leaves]
  exact mem_biUnion.mpr ⟨b,hb,hx⟩

theorem sum_leaves (ht : T.Separated) (k : ℕ) (a : α) (f : α → ℝ) :
    ∑ x ∈ T.leaves (k+1) a, f x =
      ∑ b ∈ T.kids a, ∑ x ∈ T.leaves k b, f x := by
  rw [leaves,sum_biUnion (ht k a)]

theorem sum_selected (ht : T.Separated) (k : ℕ) (a : α) (S : Finset α) (f : α → ℝ) :
    ∑ x ∈ T.leaves (k+1) a ∩ S, f x =
      ∑ b ∈ T.kids a, ∑ x ∈ T.leaves k b ∩ S, f x := by
  have he : T.leaves (k+1) a ∩ S =
      (T.kids a).biUnion (fun b => T.leaves k b ∩ S) := by
    ext x
    simp only [leaves,mem_inter,mem_biUnion]
    constructor
    · rintro ⟨⟨b,hb,hx⟩,hs⟩
      exact ⟨b,hb,hx,hs⟩
    · rintro ⟨b,hb,hx,hs⟩
      exact ⟨⟨b,hb,hx⟩,hs⟩
  rw [he,sum_biUnion ((ht k a).mono (fun _ => inter_subset_left))]

variable [DecidableEq β]

/-- Number of terminal leaves under the children in a projected bin. -/
def binCount (v : V) (k : ℕ) (a : α) (j : β) :=
  ∑ b ∈ T.kids a with T.bin v a b = j, T.count k b

def prob (v : V) (k : ℕ) (a : α) (j : β) :=
  T.binCount v k a j / T.count (k+1) a

theorem binCount_nonneg (v : V) (k : ℕ) (a : α) (j : β) :
    0 ≤ T.binCount v k a j :=
  sum_nonneg fun b _ => T.count_nonneg k b

theorem prob_nonneg (v : V) (k : ℕ) (a : α) (j : β) :
    0 ≤ T.prob v k a j :=
  div_nonneg (T.binCount_nonneg v k a j) (T.count_nonneg (k+1) a)

theorem count_le_binCount (v : V) (k : ℕ) {a b : α} (hb : b ∈ T.kids a) :
    T.count k b ≤ T.binCount v k a (T.bin v a b) := by
  exact single_le_sum (f := T.count k) (fun x _ => T.count_nonneg k x)
    (mem_filter.mpr ⟨hb,rfl⟩)

theorem prob_pos (v : V) {k : ℕ} {a b x : α} (hb : b ∈ T.kids a)
    (hx : x ∈ T.leaves k b) : 0 < T.prob v k a (T.bin v a b) :=
  div_pos ((T.count_pos hx).trans_le (T.count_le_binCount v k hb))
    (T.count_pos (T.sub_leaves hb hx))

theorem prob_sum (ht : T.Separated) (v : V) (k : ℕ) (a : α) :
    ∑ j ∈ (T.kids a).image (T.bin v a), T.prob v k a j =
      T.count (k+1) a / T.count (k+1) a := by
  unfold prob binCount
  rw [← sum_div,sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem _ hb) (T.count k),
    ← T.count_succ ht]

theorem prob_sum_le (ht : T.Separated) (v : V) (k : ℕ) (a : α) :
    ∑ j ∈ (T.kids a).image (T.bin v a), T.prob v k a j ≤ 1 := by
  rw [T.prob_sum ht]
  by_cases hz : T.count (k+1) a = 0
  · simp [hz]
  exact (div_self hz).le

/-- The product of the conditional projected probabilities along a leaf.
Using the sum over children avoids any choice of a path outside the tree. -/
def score (v : V) : ℕ → α → α → ℝ
  | 0, a, x => if a = x then 1 else 0
  | k+1, a, x => ∑ b ∈ T.kids a, if x ∈ T.leaves k b then
        T.prob v k a (T.bin v a b) * score v k b x else 0

theorem score_step (ht : T.Separated) (v : V) {k : ℕ} {a b x : α}
    (hb : b ∈ T.kids a) (hx : x ∈ T.leaves k b) :
    T.score v (k+1) a x = T.prob v k a (T.bin v a b) * T.score v k b x := by
  rw [score,sum_eq_single_of_mem b hb,if_pos hx]
  intro c hc hcb
  exact if_neg (fun hx' => (disjoint_left.mp (ht k a hc hb hcb)) hx' hx)

theorem score_pos (ht : T.Separated) (v : V) {k : ℕ} {a x : α}
    (hx : x ∈ T.leaves k a) : 0 < T.score v k a x := by
  induction k generalizing a with
  | zero =>
    simp only [leaves,mem_singleton] at hx
    simp [score,hx]
  | succ k ih =>
    rw [leaves] at hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    rw [T.score_step ht v hb hx]
    exact mul_pos (T.prob_pos v hb hx) (ih hx)

end Tree
end PinnedFourier.Records
