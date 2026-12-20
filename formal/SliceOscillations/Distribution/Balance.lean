import SliceOscillations.Distribution.Correlation

/-! The centered angular covariance has integral zero, and takes
both signs. Its value at zero is the positive variance. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Balance

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles Correlation

theorem centered_zero : (∫ x, centered x) = 0 := by
  change (∫ x, phase x - Angles.value id) = 0
  rw [integral_sub Statistics.integrable (integrable_const _),integral_const,smul_eq_mul]
  change (∫ x, phase x) - (volume : Measure Torus).real univ *
    ((∫ x, phase x) / (volume : Measure Torus).real univ) = 0
  rw [mul_div_cancel₀ _ measureReal_univ_pos.ne',sub_self]

theorem kernel :
    Integrable (uncurry (fun z x : Torus => centered x * centered (x+z)))
      ((volume : Measure Torus).prod (volume : Measure Torus)) := by
  have m : Measurable (uncurry (fun z x : Torus => centered x * centered (x+z))) :=
    (Correlation.measurable.comp measurable_snd).mul
      (Correlation.measurable.comp (measurable_snd.add measurable_fst))
  refine (integrable_const (25*25:ℝ)).mono' m.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖centered x.2 * centered (x.2+x.1)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (bounded _) (bounded _) (norm_nonneg _) (by norm_num)

theorem average : (∫ z, cov z) = 0 := by
  have zero (x : Torus) : (∫ z, centered x * centered (x+z)) = 0 := by
    rw [integral_const_mul,integral_add_left_eq_self,centered_zero,mul_zero]
  unfold cov ErgodicMean.mean
  rw [integral_div,integral_integral_swap kernel]
  simp only [zero,integral_zero,zero_div]

theorem negative : ∃ z, cov z < 0 := by
  by_contra! h
  have i : Integrable cov volume :=
    Correlation.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : cov =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg h i).mp average
  have f := Measure.eq_of_ae_eq e Correlation.continuous continuous_const
  exact Correlation.positive.ne' (congrFun f 0)

end SliceOscillations.Distribution.Balance
