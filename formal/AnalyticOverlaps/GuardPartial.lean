import AnalyticOverlaps.GuardCost
import Mathlib.Logic.Equiv.PartialEquiv

/-! Mass transported by partial injections. Edges outside the domain are
absent, so every missing source point contributes its full mass to loss. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset
open scoped Classical

variable {X Y Z : Type*}

def share (f : PartialEquiv X Y) (a : X → ℝ) (b : Y → ℝ) (x : X) :=
  if x ∈ f.source then min (a x) (b (f x)) else 0

lemma share_le (f : PartialEquiv X Y) {a : X → ℝ} (ha : ∀ x, 0 ≤ a x)
    (b : Y → ℝ) (x : X) : share f a b x ≤ a x := by
  unfold share
  split
  · exact min_le_left _ _
  · exact ha x

lemma share_nonneg (f : PartialEquiv X Y) {a : X → ℝ} {b : Y → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (x : X) :
    0 ≤ share f a b x := by
  unfold share
  split
  · exact le_min (ha x) (hb (f x))
  · exact le_rfl

variable [Fintype X] [Fintype Y]

def loss (f : PartialEquiv X Y) (a : X → ℝ) (b : Y → ℝ) :=
  (∑ x, a x) - ∑ x, share f a b x

omit [Fintype Y] in
lemma loss_nonneg (f : PartialEquiv X Y) {a : X → ℝ} (ha : ∀ x, 0 ≤ a x)
    (b : Y → ℝ) : 0 ≤ loss f a b :=
  sub_nonneg.mpr (sum_le_sum fun x _ => share_le f ha b x)

lemma sum_source (f : PartialEquiv X Y) (b : Y → ℝ) :
    (∑ x ∈ univ.filter (· ∈ f.source), b (f x)) =
    ∑ y ∈ univ.filter (· ∈ f.target), b y := by
  refine sum_nbij' f f.symm ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hx => mem_filter.mpr ⟨mem_univ _, f.map_source (mem_filter.mp hx).2⟩
  · exact fun _ hy => mem_filter.mpr ⟨mem_univ _, f.map_target (mem_filter.mp hy).2⟩
  · exact fun _ hx => f.left_inv (mem_filter.mp hx).2
  · exact fun _ hy => f.right_inv (mem_filter.mp hy).2

lemma sum_source_le (f : PartialEquiv X Y) {b : Y → ℝ} (hb : ∀ y, 0 ≤ b y) :
    (∑ x ∈ univ.filter (· ∈ f.source), b (f x)) ≤ ∑ y, b y := by
  rw [sum_source]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hb y)

lemma loss_symm (f : PartialEquiv X Y) {a : X → ℝ} {b : Y → ℝ}
    (hab : ∑ x, a x = ∑ y, b y) : loss f.symm b a = loss f a b := by
  unfold loss share
  rw [hab, ← sum_filter, ← sum_filter, PartialEquiv.symm_source,
    ← sum_source f (fun y => min (b y) (a (f.symm y)))]
  refine congrArg ((∑ y, b y) - ·) (sum_congr rfl fun x hx => ?_)
  rw [f.left_inv (mem_filter.mp hx).2, min_comm]

/-- The cost of a concatenation is bounded by the sum of the costs. -/
lemma loss_trans (f : PartialEquiv X Y) (g : PartialEquiv Y Z)
    {a : X → ℝ} {b : Y → ℝ} {c : Z → ℝ}
    (hb : ∀ y, 0 ≤ b y) :
    loss (f.trans g) a c ≤ loss f a b + loss g b c := by
  let z (y : Y) := b y - share g b c y
  have hz : ∀ y, 0 ≤ z y := fun y => sub_nonneg.mpr (share_le g hb c y)
  have lower (x : X) : share f a b x - share (f.trans g) a c x ≤
      if x ∈ f.source then z (f x) else 0 := by
    by_cases hx : x ∈ f.source
    · by_cases hy : f x ∈ g.source
      · simp only [share, PartialEquiv.trans_source, Set.mem_inter_iff,
          Set.mem_preimage, hx, hy, true_and, if_true, PartialEquiv.trans_apply, z]
        rcases le_total (a x) (c (g (f x))) with h|h
        · rw [min_eq_left h]
          exact le_trans (sub_nonpos.mpr (min_le_left _ _))
            (sub_nonneg.mpr (min_le_left _ _))
        rw [min_eq_right h]
        exact sub_le_sub (min_le_right _ _) (min_le_right _ _)
      simp only [share, PartialEquiv.trans_source, Set.mem_inter_iff,
        Set.mem_preimage, hx, hy, and_false, if_false, if_true, z, sub_zero]
      exact min_le_right _ _
    simp [share, PartialEquiv.trans_source, hx]
  have hs := sum_le_sum (s := univ) (fun x _ => lower x)
  rw [← sum_filter, sum_sub_distrib] at hs
  have hh := hs.trans (sum_source_le f hz)
  simp only [z, sum_sub_distrib] at hh
  unfold loss
  linarith

end AnalyticOverlaps.Guard
