import AnalyticOverlaps.GuardRow

/-! One layer of reverse-deterministic observations. Successor and word
determine predecessor. We charge both relative entropies and the
forward ambiguity to an entropy increment plus twice the cost of
changing the original word probabilities. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset Real AnalyticOverlaps.Test

variable {U X Y Z : Type*} [Fintype U] [Fintype X] [Fintype Y] [DecidableEq X]

/-- A table is indexed first by word, then by state. -/
def marginal (w : U → Y → ℝ) (y : Y) := ∑ u, w u y

def entropy (a : Y → ℝ) := -∑ y, L (a y)

def fee (w : U → Y → ℝ) (q : U → ℝ) :=
  ∑ u, penalty (w u) (fun y => q u * marginal w y)

omit [Fintype Y] in
lemma marginal_nonneg {w : U → Y → ℝ} (hw : ∀ u y, 0 ≤ w u y) (y : Y) :
    0 ≤ marginal w y := sum_nonneg fun u _ => hw u y

omit [Fintype Y] in
lemma le_marginal {w : U → Y → ℝ} (hw : ∀ u y, 0 ≤ w u y) (u : U) (y : Y) :
    w u y ≤ marginal w y :=
  single_le_sum (s := univ) (f := fun i => w i y) (fun i _ => hw i y) (mem_univ u)

omit [Fintype Y] in
lemma marginal_support {w : U → Y → ℝ} (hw : ∀ u y, 0 ≤ w u y) (u : U) (y : Y)
    (h : marginal w y = 0) : w u y = 0 :=
  le_antisymm ((le_marginal hw u y).trans_eq h) (hw u y)

lemma weighted_entropy (w : U → Y → ℝ) :
    ∑ u, ∑ y, w u y * log (marginal w y) = -entropy (marginal w) := by
  rw [sum_comm]
  simp only [entropy, neg_neg, L, ← sum_mul]
  rfl

def previous (p : U → Y → X) (w : U → Y → ℝ) (u : U) :=
  aggregate (p u) (w u)

omit [Fintype X] [Fintype U] in
lemma previous_nonneg (p : U → Y → X) {w : U → Y → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (u : U) (x : X) : 0 ≤ previous p w u x :=
  aggregate_nonneg (p u) (hw u) x

lemma previous_mass (p : U → Y → X) (w : U → Y → ℝ) :
    ∑ y, marginal w y = ∑ x, marginal (previous p w) x := by
  unfold marginal previous
  rw [sum_comm, sum_comm (s := (univ : Finset X))]
  simp only [aggregate_total]

/-- The cost at an individual step, in nats. -/
def stepCost (p : U → Y → X) (w : U → Y → ℝ) (q : U → ℝ) :=
  entropy (marginal w) - entropy (marginal (previous p w)) +
    2 * fee (previous p w) q

theorem stepCost_rows (p : U → Y → X) {w : U → Y → ℝ} {q : U → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (hq : ∀ u, 0 < q u) :
    stepCost p w q = ∑ u, rowCost (p u) (w u) (q u) (marginal w)
      (marginal (previous p w)) := by
  have h (u : U) := rowCost_eq (p u) (hq u) (previous_mass p w)
    (marginal_support hw u) (marginal_support (previous_nonneg p hw) u)
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  change _ = 2 * fee (previous p w) q +
    (∑ u, ∑ x, previous p w u x * log (marginal (previous p w) x)) - _
  rw [weighted_entropy, weighted_entropy]
  unfold stepCost
  ring

lemma stepCost_nonneg (p : U → Y → X) {w : U → Y → ℝ} {q : U → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (hq : ∀ u, 0 < q u) :
    0 ≤ stepCost p w q := by
  rw [stepCost_rows p hw hq]
  exact sum_nonneg fun u _ => rowCost_nonneg _ (hw u) (hq u)
    (marginal_nonneg hw) (marginal_nonneg (previous_nonneg p hw))
    (marginal_support hw u) (marginal_support (previous_nonneg p hw) u)

theorem step_loss [Nonempty Y] (p : U → Y → X) {w : U → Y → ℝ} {q : U → ℝ}
    (hw : ∀ u y, 0 ≤ w u y) (hq : ∀ u, 0 < q u)
    (h1 : ∑ y, marginal w y = 1) (u : U) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    r*q u * loss (branch (p u) (w u) (hw u)) (marginal w) (marginal (previous p w)) ≤
      stepCost p w q + 4*r^2 := by
  have hmass : ∑ y, w u y ≤ 1 :=
    (sum_le_sum fun y _ => le_marginal hw u y).trans_eq h1
  have hc : rowCost (p u) (w u) (q u) (marginal w)
      (marginal (previous p w)) ≤ stepCost p w q := by
    rw [stepCost_rows p hw hq]
    exact single_le_sum (fun v _ => rowCost_nonneg _ (hw v) (hq v)
      (marginal_nonneg hw) (marginal_nonneg (previous_nonneg p hw))
      (marginal_support hw v) (marginal_support (previous_nonneg p hw) v)) (mem_univ u)
  have he := row_loss (p u) (hw u) (hq u) (marginal_nonneg hw)
    (marginal_nonneg (previous_nonneg p hw)) (marginal_support hw u)
    (marginal_support (previous_nonneg p hw) u) hr hr'
  exact he.trans (add_le_add hc (mul_le_of_le_one_right (by positivity) hmass))

end AnalyticOverlaps.Guard
