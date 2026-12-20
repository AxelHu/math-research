import SliceOscillations.Strips.Matrix
import SliceOscillations.Strips.Heavy

/-! A heavy window cannot recur after three steps. Its second successor is outside both light bands. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Third

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Scale Fold

theorem outside_right {t : ℝ} (a : 1/2 < t) : ¬light t := by
  rintro (⟨b,c⟩|⟨b,c⟩) <;> linarith

theorem outside_left {t : ℝ} (a : t < 1/4) : ¬light t := by
  rintro (⟨b,c⟩|⟨b,c⟩) <;> linarith

theorem later : Matrix.Chart 11753 10296 Heavy.edge (fun t => ¬light t) := by
  intro x y a h p
  rw [ratio,abs_of_pos a,min_eq_right h,max_eq_left h] at p
  unfold Matrix.X Matrix.Y
  rcases p with p|p
  · obtain ⟨u,v⟩ := abs_le.mp ((div_le_iff₀ a).mp p)
    have b : 0 < 11753*x-10296*y := by linarith
    rw [same b (by linarith) (by linarith)]
    exact outside_right ((lt_div_iff₀ b).mpr (by linarith))
  have l := (le_div_iff₀ a).mp p
  rcases le_total 0 y with m|m
  · rw [abs_of_nonneg m] at l h
    have b : 0 < 10296*x+11753*y := by linarith
    rw [Fold.swap,same b (by linarith) (by linarith)]
    exact outside_left ((div_lt_iff₀ b).mpr (by linarith))
  rw [abs_of_nonpos m] at l h
  have b : 0 < 11753*x-10296*y := by linarith
  have c : 10296*x+11753*y ≤ 0 := by linarith
  have d : -(10296*x+11753*y) ≤ 11753*x-10296*y := by linarith
  rw [ratio,abs_of_pos b,abs_of_nonpos c,min_eq_right d,max_eq_left d]
  exact outside_left ((div_lt_iff₀ b).mpr (by linarith))

theorem third {v : Circle} (p : Heavy.edge (Scale.slope v)) :
    ¬Heavy.edge (Scale.slope (v * spin 1 * spin 1 * spin 1)) := by
  intro q
  have h := RotationLaw.backward q
  rw [mul_assoc,← spin_add,Matrix.twice] at h
  exact Matrix.all later (Scale.positive v) p h

end SliceOscillations.Strips.Third
