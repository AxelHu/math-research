import SliceOscillations.Certified.Image
import SliceOscillations.Certified.Colour

/-! A slope can use either incident interval at a cut. A transition only needs to choose one successor having enough weight. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Tree

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Lattice

structure Entry where
  capacity : ℕ
  potential : ℕ
  colouring : ℕ
  circular : ℤ
  width : ℤ
  low : ℤ
  high : ℤ

inductive Table
  | leaf (e : Entry)
  | fork (cut : ℤ) (below above : Table)

def located : Table → ℤ → ℤ → ℝ → ℕ → Prop
  | .leaf e, l, h, t, d => t ∈ Icc (scaled l) (scaled h) ∧ d = e.potential
  | .fork k a b, l, h, t, d => located a l k t d ∨ located b k h t d

def enough (u w : ℤ) (r : ℕ) : Table → Bool
  | .leaf e => decide (r ≤ 15 * e.potential)
  | .fork k a b =>
    if w ≤ k then enough u w r a
    else if k ≤ u then enough u w r b
    else enough u w r a && enough u w r b

def valid (root : Table) : Table → ℤ → ℤ → Bool
  | .leaf e, l, h =>
    Image.inside l h &&
    Image.inside e.low e.high &&
    decide (750 ≤ e.potential ∧ e.potential ≤ 7500) &&
    Lattice.WidthOK l h e.circular e.width &&
    Colour.check l h e.width e.capacity e.colouring &&
    (Image.frontOK l h e.low e.high || Image.sideOK l h e.low e.high) &&
    enough e.low e.high (4 * e.capacity * e.potential) root
  | .fork k a b, l, h => valid root a l k && valid root b k h

def Good (r : Table) := valid r r (-den) den

theorem start (a : Table) {l h : ℤ} {t : ℝ} (x : t ∈ Icc (scaled l) (scaled h)) :
    ∃ d : ℕ, located a l h t d := by
  induction a generalizing l h with
  | leaf e => exact ⟨e.potential,x,rfl⟩
  | fork k a b ih jh =>
    rcases le_total t (scaled k) with y|y
    · obtain ⟨d,q⟩ := ih (l := l) (h := k) ⟨x.1,y⟩
      exact ⟨d,Or.inl q⟩
    obtain ⟨d,q⟩ := jh (l := k) (h := h) ⟨y,x.2⟩
    exact ⟨d,Or.inr q⟩

theorem next_weight {a : Table} {l h u w : ℤ} {r : ℕ} {t : ℝ}
    (ok : enough u w r a) (x : t ∈ Icc (scaled l) (scaled h))
    (z : t ∈ Icc (scaled u) (scaled w)) :
    ∃ d, located a l h t d ∧ r ≤ 15*d := by
  induction a generalizing l h with
  | leaf e => exact ⟨e.potential,⟨x,rfl⟩,of_decide_eq_true ok⟩
  | fork k a b ih jh =>
    have use_left (c : enough u w r a) (y : t ≤ scaled k) :
        ∃ d, located (.fork k a b) l h t d ∧ r ≤ 15*d := by
      obtain ⟨d,q,m⟩ := ih (l := l) (h := k) c ⟨x.1,y⟩
      exact ⟨d,Or.inl q,m⟩
    have use_right (c : enough u w r b) (y : scaled k ≤ t) :
        ∃ d, located (.fork k a b) l h t d ∧ r ≤ 15*d := by
      obtain ⟨d,q,m⟩ := jh (l := k) (h := h) c ⟨y,x.2⟩
      exact ⟨d,Or.inr q,m⟩
    rw [enough] at ok
    split at ok
    next g => exact use_left ok (z.2.trans (Lattice.monotone g))
    split at ok
    next g => exact use_right ok ((Lattice.monotone g).trans z.1)
    obtain ⟨c,d⟩ := Colour.both ok
    exact (le_total t (scaled k)).elim (use_left c) (use_right d)

end SliceOscillations.Certified.Tree
