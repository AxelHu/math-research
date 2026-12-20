import SliceOscillations.Strips.Matrix
import SliceOscillations.Strips.Medium

/-! One-step separation of the six-hit windows and two-step separation of the same windows. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Exclusion

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Scale Fold Medium

theorem low {t : ℝ} (a : 1/25 < t) (b : t < 12/25) : ¬zone t := by
  rintro (h|⟨u,v⟩|h) <;> linarith

theorem high {t : ℝ} (a : 13/25 < t) (b : t < 24/25) : ¬zone t := by
  rintro (h|⟨u,v⟩|h) <;> linarith

theorem next : Matrix.Chart 117 44 zone (fun t => ¬zone t) := by
  intro x y a h p
  rw [ratio,abs_of_pos a,min_eq_right h,max_eq_left h] at p
  unfold Matrix.X Matrix.Y
  rcases p with p|⟨p,q⟩|p
  · obtain ⟨u,v⟩ := abs_le.mp ((div_le_iff₀ a).mp p)
    have b : 0 < 117*x-44*y := by linarith
    rw [same b (by linarith) (by linarith)]
    exact low ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))
  · have l := (le_div_iff₀ a).mp p
    have r := (div_le_iff₀ a).mp q
    rcases le_total 0 y with m|m
    · rw [abs_of_nonneg m] at l r
      have b : 0 < 44*x+117*y := by linarith
      rw [Fold.swap,same b (by linarith) (by linarith)]
      exact high ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))
    rw [abs_of_nonpos m] at l r
    have b : 0 < 117*x-44*y := by linarith
    have c : 44*x+117*y ≤ 0 := by linarith
    have d : -(44*x+117*y) ≤ 117*x-44*y := by linarith
    rw [ratio,abs_of_pos b,abs_of_nonpos c,min_eq_right d,max_eq_left d]
    exact low ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))
  have l := (le_div_iff₀ a).mp p
  rcases le_total 0 y with m|m
  · rw [abs_of_nonneg m] at l h
    have b : 0 < 44*x+117*y := by linarith
    rw [Fold.swap,same b (by linarith) (by linarith)]
    exact low ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))
  rw [abs_of_nonpos m] at l h
  have b : 0 < 117*x-44*y := by linarith
  have c : 44*x+117*y ≤ 0 := by linarith
  have d : -(44*x+117*y) ≤ 117*x-44*y := by linarith
  rw [ratio,abs_of_pos b,abs_of_nonpos c,min_eq_right d,max_eq_left d]
  exact low ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))

theorem later : Matrix.Chart 11753 10296 zone (fun t => ¬zone t) := by
  intro x y a h p
  rw [ratio,abs_of_pos a,min_eq_right h,max_eq_left h] at p
  unfold Matrix.X Matrix.Y
  rcases p with p|⟨p,q⟩|p
  · obtain ⟨u,v⟩ := abs_le.mp ((div_le_iff₀ a).mp p)
    have b : 0 < 11753*x-10296*y := by linarith
    rw [same b (by linarith) (by linarith)]
    exact high ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))
  · have l := (le_div_iff₀ a).mp p
    have r := (div_le_iff₀ a).mp q
    rcases le_total 0 y with m|m
    · rw [abs_of_nonneg m] at l r
      have b : 0 < 10296*x+11753*y := by linarith
      rw [Fold.swap,same b (by linarith) (by linarith)]
      exact low ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))
    rw [abs_of_nonpos m] at l r
    have b : 0 < 11753*x-10296*y := by linarith
    rw [same b (by linarith) (by linarith)]
    exact low ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))
  have l := (le_div_iff₀ a).mp p
  rcases le_total 0 y with m|m
  · rw [abs_of_nonneg m] at l h
    have b : 0 < 10296*x+11753*y := by linarith
    rw [Fold.swap,same b (by linarith) (by linarith)]
    exact low ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))
  rw [abs_of_nonpos m] at l h
  have b : 0 < 11753*x-10296*y := by linarith
  have c : 10296*x+11753*y ≤ 0 := by linarith
  have d : -(10296*x+11753*y) ≤ 11753*x-10296*y := by linarith
  rw [ratio,abs_of_pos b,abs_of_nonpos c,min_eq_right d,max_eq_left d]
  exact low ((lt_div_iff₀ b).mpr (by linarith)) ((div_lt_iff₀ b).mpr (by linarith))

theorem once {v : Circle} (p : zone (Scale.slope v)) : ¬zone (Scale.slope (v * spin 1)) := by
  rw [RotationLaw.turn]
  exact Matrix.all next (Scale.positive v) p

theorem twice {v : Circle} (p : zone (Scale.slope v)) :
    ¬zone (Scale.slope (v * spin 1 * spin 1)) := by
  rw [mul_assoc,← spin_add,Matrix.twice]
  exact Matrix.all later (Scale.positive v) p

end SliceOscillations.Strips.Exclusion
