import SliceOscillations.Strips.Rows

/-! If eight first-level cells are hit then one of the two lattice axes or
a diagonal is nearly parallel to the slicing line. Only three integer differences
are needed to certify this. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Heavy

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Scale Pigeon Rows

def edge (t : ℝ) : Prop := t ≤ 1/50 ∨ 243/250 ≤ t

theorem mirror {S : Finset ℕ} {t w : ℝ} (a : Allowed S t w) :
    Allowed S (1-t) w := by
  intro k b
  obtain ⟨j,h⟩ := a k b
  refine ⟨k-j,?_⟩
  rw [Int.cast_sub,Int.cast_natCast,show (1-t)*k-((k:ℝ)-j) = -(t*k-j) by ring,abs_neg]
  exact h

theorem reduce {S : Finset ℕ} {t w : ℝ} (r : Pigeon.Rows S)
    (a : Allowed S t w) (m : 7 < S.card) (p : t ≤ 1/2) (q : w ≤ 39/200) :
    7*t ≤ w := by
  obtain ⟨u,v,b⟩ := gaps r m
  have i := Rows.small (a 1 u) (by norm_num;linarith)
  norm_num at i
  have j := Rows.small (a 3 v) (by norm_num;linarith)
  norm_num at j
  have h := Rows.small (a 7 b) (by norm_num;linarith)
  norm_num at h
  linarith

theorem heavy {v : Circle} {y : ℝ} (m : 7 < count v y univ 1) : edge (Scale.slope v) := by
  rw [← Rows.card] at m
  have s := rows v y
  have a := allowed v y
  rcases le_total (Scale.slope v) (1/2) with p|p
  · have t := reduce s a m p (whole v)
    have u := axis (v := v) (by linarith [whole v])
    exact Or.inl (by linarith)
  have t := reduce s (mirror a) m (by linarith) (whole v)
  exact Or.inr (by linarith [whole v])

theorem seven {v : Circle} (h : ¬edge (Scale.slope v)) : Children.Cap v 7 :=
  fun _ => le_of_not_gt fun t => h (heavy t)

end SliceOscillations.Strips.Heavy
