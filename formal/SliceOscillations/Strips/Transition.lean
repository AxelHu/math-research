import SliceOscillations.Strips.Weights

/-! A one-step inequality for the sixth power of every local branching number. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Transition

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open scoped Classical
open Weights

theorem bound (v : Circle) : ∃ m : ℕ, Children.Cap v m ∧ m^6*D v ≤ 36400*D (R v) := by
  by_cases h : E v
  · refine ⟨13,Rows.cap _,?_⟩
    rw [after_heavy h,D,if_pos h]
    decide
  by_cases z : Z v
  · refine ⟨7,Heavy.seven h,?_⟩
    rw [after_medium h z,D,if_neg h,if_pos z]
    decide
  by_cases u : E (P v)
  · have a := TwoSteps.forward u
    change Children.Cap (R (P v)) 4 at a
    rw [rp] at a
    refine ⟨4,a,?_⟩
    have b := two_after_heavy u
    rw [rp] at b
    rw [b,D,if_neg h,if_neg z,if_pos u]
    decide
  by_cases p : Z (P v)
  · refine ⟨5,Medium.five z,?_⟩
    have a := second p
    rw [rp] at a
    rw [D,if_neg h,if_neg z,if_neg u,if_pos p]
    exact le_trans (by decide) (Nat.mul_le_mul_left 36400 (quiet a))
  by_cases t : E (P (P v))
  · refine ⟨5,Medium.five z,?_⟩
    have a := third t
    rw [rp,rp] at a
    rw [D,if_neg h,if_neg z,if_neg u,if_neg p,if_pos t]
    exact le_trans (by decide) (Nat.mul_le_mul_left 36400 (open_site a))
  have d : D v = 487703125 := by rw [D,if_neg h,if_neg z,if_neg u,if_neg p,if_neg t]
  by_cases j : E (R v)
  · refine ⟨4,TwoSteps.backward j,?_⟩
    rw [d,D,if_pos j]
    decide
  refine ⟨5,Medium.five z,?_⟩
  rw [d]
  exact le_trans (by decide) (Nat.mul_le_mul_left 36400 (open_site j))

theorem lift (v : Circle) (y : ℝ) (n : ℕ) :
    count v y univ (n+1)^6 * D (v * spin n) ≤
      count v y univ n^6 * 36400 * D (v * spin (n+1)) := by
  obtain ⟨m,a,b⟩ := bound (v * spin n)
  rw [R,mul_assoc,← spin_add] at b
  calc
    _ ≤ (count v y univ n*m)^6 * D (v * spin n) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Children.lift a y) _)
    _ = count v y univ n^6 * (m^6 * D (v * spin n)) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := by rw [mul_assoc _ 36400]; exact Nat.mul_le_mul_left _ b

end SliceOscillations.Strips.Transition
