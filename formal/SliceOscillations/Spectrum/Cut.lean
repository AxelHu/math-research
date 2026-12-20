import SliceOscillations.Spectrum.Band

/-! A one-coordinate cutoff keeps a prescribed nonzero mode,
kills everything outside its band, and has bounded multiplier.
Summability on a smaller band would imply summability of the filtered
signal on a larger one. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Cut

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual

def slice (f : Torus → ℂ) (z : Torus) (j : ℤ) (r : ℝ) :=
  Filters.combine f (fun i : ℤ => i • z) (Band.filterAt (j • z) r)

variable {f : Torus → ℂ} {z : Torus} {j n : ℤ} {r : ℝ}

theorem signal (s : Signal f) (z : Torus) (j : ℤ) (r : ℝ) :
    Signal (slice f z j r) :=
  Filters.preserves s _ (Band.sum _ _)

theorem coeff (s : Signal f) (z : Torus) (j n : ℤ) (r : ℝ) :
    fourierCoeff (slice f z j r) n =
      Parseval.corr (Band.arc r) (n • z - j • z) * fourierCoeff f n := by
  rw [slice,Multiplier.single s z (Band.sum _ _),Band.expansion]

theorem keeps (s : Signal f) (z : Torus) (p : 0 < r) (u : fourierCoeff f j ≠ 0) :
    fourierCoeff (slice f z j r) j ≠ 0 := by
  rw [coeff s,sub_self]
  exact mul_ne_zero (Band.at_zero p) u

theorem kills (s : Signal f) (out : n • z ∉ ball (j • z) r) :
    fourierCoeff (slice f z j r) n = 0 := by
  rw [coeff s,Band.outside out,zero_mul]

def cost (r : ℝ) := ∑' i, ‖Parseval.weights (Band.arc r) i‖

theorem nonneg (r : ℝ) : 0 ≤ cost r := tsum_nonneg fun _ => norm_nonneg _

theorem bound (s : Signal f) (z : Torus) (j n : ℤ) (r : ℝ) :
    ‖fourierCoeff (slice f z j r) n‖ ≤ cost r * ‖fourierCoeff f n‖ := by
  rw [coeff s,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  let t := n • z - j • z
  have h : Summable (fun i => ‖Parseval.weights (Band.arc r) i * fourier i t‖) := by
    simp only [norm_mul,Multiplier.unit,mul_one]
    exact Parseval.summable (Band.square r)
  rw [← (Parseval.expansion (Band.square r) t).tsum_eq]
  simpa only [norm_mul,Multiplier.unit,mul_one] using norm_tsum_le_tsum_norm h

def amplitude (f : Torus → ℂ) (s : Set ℤ) :=
  s.indicator (fun n => ‖fourierCoeff f n‖)

theorem summable (s : Signal f) {U W : Set ℤ}
    (sub : ∀ n ∈ U, n • z ∈ ball (j • z) r → n ∈ W)
    (a : Summable (amplitude f W)) : Summable (amplitude (slice f z j r) U) := by
  apply Summable.of_nonneg_of_le _ _ (a.mul_left (cost r))
  · intro i
    exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  intro i
  have p : 0 ≤ cost r * amplitude f W i :=
    mul_nonneg (nonneg r) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  by_cases u : i ∈ U
  · unfold amplitude
    rw [indicator_of_mem u]
    by_cases b : i • z ∈ ball (j • z) r
    · rw [indicator_of_mem (sub _ u b)]
      exact bound s _ _ _ _
    rw [kills s b,norm_zero]
    exact p
  rw [amplitude,indicator_of_notMem u]
  exact p

end SliceOscillations.Spectrum.Cut
