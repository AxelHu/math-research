import AnalyticOverlaps.Observable

/-! All the tests use the same observation. There is no loss depending
on the depth of the tree or the number of levels with no actual split. -/

noncomputable section
namespace AnalyticOverlaps.Test
open Finset

variable {X Y : Type*} [DecidableEq X] [Fintype Y]

/-- Joint masses: the row is a label and the column an observation. -/
def table (w : X → Y → ℝ) (S : Finset X) : Y → ℝ := ∑ x ∈ S, w x

variable (w : X → Y → ℝ)

omit [DecidableEq X] [Fintype Y] in
lemma table_nonneg (hw : ∀ x y, 0 ≤ w x y) (S : Finset X) :
    ∀ y, 0 ≤ table w S y := by
  intro y
  rw [table, sum_apply]
  exact sum_nonneg (fun i _ => hw i y)

def labelEntropy (S : Finset X) :=
  L (mass (table w S)) - ∑ x ∈ S, L (mass (w x))

def information (S : Finset X) :=
  (∑ x ∈ S, negEntropy (w x)) - negEntropy (table w S)

/-- Empty and one-label cells need no test. At a true split the
child that is tested is listed first. -/
inductive Resolvable (β : ℝ) : Finset X → Prop where
  | empty : Resolvable β ∅
  | single (x : X) : Resolvable β {x}
  | join {S T : Finset X} (hd : Disjoint S T)
      (ht : Detects β (table w S) (table w T))
      (left : Resolvable β S) (right : Resolvable β T) :
      Resolvable β (S ∪ T)

lemma labelEntropy_union {S T : Finset X} (hd : Disjoint S T) :
    labelEntropy w (S ∪ T) =
      labelEntropy w S + labelEntropy w T + h (mass (table w S)) (mass (table w T)) := by
  unfold labelEntropy table h
  rw [sum_union hd, sum_union hd, mass_add]
  ring

lemma information_union {S T : Finset X} (hd : Disjoint S T) :
    information w (S ∪ T) =
      information w S + information w T + gain (table w S) (table w T) := by
  unfold information table gain
  rw [sum_union hd, sum_union hd]
  ring

/-- Entropy of the leaf label is bounded by the information in the
single shared observation. The bound also holds after conditioning,
by applying this result to the joint masses of each conditional law. -/
theorem entropy_le_information (hw : ∀ x y, 0 ≤ w x y)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {S : Finset X}
    (ht : Resolvable w β S) :
    β ^ 3 * labelEntropy w S ≤ 193 * information w S := by
  induction ht with
  | empty =>
      simp [labelEntropy, information, negEntropy, mass, table, L]
  | single x =>
      simp [labelEntropy, information, table]
  | @join S T hd htest _ _ hS hT =>
      have hs := split_information hβ hβ1 (table_nonneg w hw S)
        (table_nonneg w hw T) htest
      rw [labelEntropy_union w hd, information_union w hd]
      linarith

end AnalyticOverlaps.Test
