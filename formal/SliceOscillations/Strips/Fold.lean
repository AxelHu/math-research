import SliceOscillations.Strips.Scale

/-! On the chart with positive dominant first component, the two heavy
regions rotate into explicit separated slope intervals. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Fold

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Scale

def light (t : ℝ) : Prop := t ∈ Icc (353/1000) (2/5) ∨ t ∈ Icc (87/200) (59/125)

def xStep (x y : ℝ) := 117*x-44*y

def yStep (x y : ℝ) := 44*x+117*y

theorem same {x y : ℝ} (a : 0 < x) (b : 0 ≤ y) (h : y ≤ x) :
    ratio x y = y/x := by
  rw [ratio,abs_of_pos a,abs_of_nonneg b,min_eq_right h,max_eq_left h]

theorem swap (x y : ℝ) : ratio x y = ratio y x := by
  rw [ratio,ratio,min_comm,max_comm]

theorem neg (x y : ℝ) : ratio (-x) (-y) = ratio x y := by
  rw [ratio,abs_neg,abs_neg]
  rfl

theorem near_axis {x y : ℝ} (a : 0 < x) (m : |y| ≤ x/50) :
    light (ratio (xStep x y) (yStep x y)) := by
  obtain ⟨b,c⟩ := abs_le.mp m
  unfold xStep yStep
  have p : 0 < 117*x-44*y := by linarith
  rw [same p (by linarith) (by linarith)]
  exact Or.inl ⟨(le_div_iff₀ p).mpr (by linarith),(div_le_iff₀ p).mpr (by linarith)⟩

theorem near_diag {x y : ℝ} (a : 0 < x) (m : 243/250*x ≤ |y|) (h : |y| ≤ x) :
    light (ratio (xStep x y) (yStep x y)) := by
  unfold xStep yStep
  rcases le_total 0 y with p|p
  · rw [abs_of_nonneg p] at m h
    have b : 0 < 44*x+117*y := by linarith
    rw [swap,same b (by linarith) (by linarith)]
    exact Or.inr ⟨(le_div_iff₀ b).mpr (by linarith),(div_le_iff₀ b).mpr (by linarith)⟩
  rw [abs_of_nonpos p] at m h
  have b : 0 < 117*x-44*y := by linarith
  have c : 44*x+117*y ≤ 0 := by linarith
  have d : -(44*x+117*y) ≤ 117*x-44*y := by linarith
  rw [ratio,abs_of_pos b,abs_of_nonpos c,min_eq_right d,max_eq_left d]
  exact Or.inr ⟨(le_div_iff₀ b).mpr (by linarith),(div_le_iff₀ b).mpr (by linarith)⟩

theorem chart {x y : ℝ} (a : 0 < x) (h : |y| ≤ x)
    (m : ratio x y ≤ 1/50 ∨ 243/250 ≤ ratio x y) :
    light (ratio (xStep x y) (yStep x y)) := by
  rw [ratio,abs_of_pos a,min_eq_right h,max_eq_left h] at m
  rcases m with b|b
  · exact near_axis a (by linarith [(div_le_iff₀ a).mp b])
  exact near_diag a ((le_div_iff₀ a).mp b) h

end SliceOscillations.Strips.Fold
