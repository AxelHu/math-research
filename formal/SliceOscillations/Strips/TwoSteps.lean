import SliceOscillations.Strips.Heavy
import SliceOscillations.Strips.RotationLaw
import SliceOscillations.Strips.Thin

/-! At most 52 descendants survive a pair of successive levels above
each hitting word. This holds at every scale, angle and offset. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.TwoSteps

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Children

theorem forward {v : Circle} (h : Heavy.edge (Scale.slope v)) :
    Cap (v * spin 1) 4 := Thin.cap (RotationLaw.forward h)

theorem backward {v : Circle} (h : Heavy.edge (Scale.slope (v * spin 1))) :
    Cap v 4 := Thin.cap (RotationLaw.backward h)

theorem pair (v : Circle) :
    ∃ k l : ℕ, Cap v k ∧ Cap (v * spin 1) l ∧ k*l ≤ 52 := by
  by_cases b : Heavy.edge (Scale.slope v)
  · exact ⟨13,4,Rows.cap _,forward b,le_rfl⟩
  by_cases t : Heavy.edge (Scale.slope (v * spin 1))
  · exact ⟨4,13,backward t,Rows.cap _,le_rfl⟩
  exact ⟨7,7,Heavy.seven b,Heavy.seven t,by decide⟩

theorem count_two (v : Circle) (y : ℝ) (n : ℕ) :
    count v y univ (n+2) ≤ count v y univ n * 52 := by
  obtain ⟨k,l,u,t,h⟩ := pair (v * spin n)
  rw [mul_assoc,← spin_add] at t
  calc
    _ ≤ count v y univ (n+1) * l := Children.lift t _
    _ ≤ count v y univ n * k * l := Nat.mul_le_mul_right _ (Children.lift u _)
    _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ h

theorem far (v : Circle) (y : ℝ) (n k : ℕ) :
    count v y univ (n+2*k) ≤ count v y univ n * 52^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,← Nat.mul_assoc]
    exact (count_two _ _ _).trans (Nat.mul_le_mul_right _ ih)

end SliceOscillations.Strips.TwoSteps
