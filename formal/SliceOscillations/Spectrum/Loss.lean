import SliceOscillations.Spectrum.Radians

/-! Band-limited covariance loss. Absolute uniform convergence and
positivity are valid for every selection of frequencies, without measurability. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Loss

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution PerfectSupport

def term (U : Set Torus) (j : ℤ) (x : Torus) :=
  amplitudes U j ^ 2 * (1-Real.cos (|(j:ℝ)| * ‖x‖))

def drop (U : Set Torus) (x : Torus) := ∑' j, term U j x

theorem full (j : ℤ) : amplitudes univ j ^ 2 = Centered.mass j := by
  rw [amplitudes,indicator_of_mem (show j ∈ {k : ℤ | Atoms.freq k ∈ univ} from mem_univ _),
    formula]
  rfl

theorem nonneg (U : Set Torus) (j : ℤ) : 0 ≤ amplitudes U j :=
  indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _

theorem zero (U : Set Torus) : amplitudes U 0 = 0 := by
  by_contra h
  exact (PerfectSupport.nonzero h).2 Centered.zero

theorem amplitude_le (U : Set Torus) (j : ℤ) : amplitudes U j ^ 2 ≤ Centered.mass j := by
  by_cases m : Atoms.freq j ∈ U
  · rw [amplitudes,indicator_of_mem (show j ∈ {k : ℤ | Atoms.freq k ∈ U} from m),formula]
    exact le_rfl
  rw [amplitudes,indicator_of_notMem (show j ∉ {k : ℤ | Atoms.freq k ∈ U} from m),zero_pow
    (by norm_num : 2 ≠ 0)]
  exact sq_nonneg _

theorem positive (U : Set Torus) (j : ℤ) (x : Torus) : 0 ≤ term U j x :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _))

theorem bound (U : Set Torus) (j : ℤ) (x : Torus) : ‖term U j x‖ ≤ Centered.mass j * 2 := by
  rw [Real.norm_of_nonneg (positive _ _ _),term]
  apply mul_le_mul (amplitude_le _ _) _ (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  linarith [Real.neg_one_le_cos (|(j:ℝ)| * ‖x‖)]

theorem summable (U : Set Torus) (x : Torus) : Summable (fun j => term U j x) :=
  Summable.of_norm_bounded (Centered.total.summable.mul_right 2) fun j => bound U j x

theorem continuous (U : Set Torus) : Continuous (drop U) :=
  continuous_tsum (fun _ => continuous_const.mul (continuous_const.sub
    (Real.continuous_cos.comp (continuous_const.mul continuous_norm))))
    (Centered.total.summable.mul_right 2) (bound U)

theorem subsum (U : Set Torus) (x : Torus) (s : Finset ℤ) :
    ∑ j ∈ s, term U j x ≤ drop U x :=
  (summable U x).sum_le_tsum s (fun j _ => positive U j x)

theorem total (x : Torus) : drop univ x = Correlation.cov 0 - Correlation.cov x := by
  have h := Centered.total.sub (Complex.hasSum_re (Centered.expansion x))
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  unfold drop
  simp_rw [term,full,← Radians.cos,mul_sub,mul_one]
  exact h.tsum_eq

end SliceOscillations.Spectrum.Loss
