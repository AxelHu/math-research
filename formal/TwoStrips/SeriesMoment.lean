import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Absolute convergence, the moment of the projected series, and concentration at zero.
No independence or invariance of the summands is needed here. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace TwoStrips.SeriesMoment

abbrev C := AddCircle (1 : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- Tonelli's equality, keeping the exceptional infinite values in the nonnegative integral. -/
private theorem totalMass_eq (hI : ∀ n, Integrable (X n) μ)
    (hS : Summable (fun n => ∫ ω, |X n ω| ∂μ)) :
    (∫⁻ ω, ∑' n, ‖X n ω‖ₑ ∂μ) = ENNReal.ofReal (∑' n, ∫ ω, |X n ω| ∂μ) := by
  rw [lintegral_tsum (fun n => (hI n).aestronglyMeasurable.enorm),
    ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun ω => abs_nonneg (X n ω))) hS]
  exact tsum_congr (fun n => (ofReal_integral_norm_eq_lintegral_enorm (hI n)).symm)

/-- The real representatives converge absolutely almost everywhere. -/
theorem ae_summable_abs (hI : ∀ n, Integrable (X n) μ)
    (hS : Summable (fun n => ∫ ω, |X n ω| ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun n => |X n ω|) := by
  have hfin := (totalMass_eq hI hS).trans_ne ENNReal.ofReal_ne_top
  refine (ae_lt_top' (AEMeasurable.ennreal_tsum (fun n => (hI n).1.enorm)) hfin).mono ?_
  intro ω hω
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hω.ne

theorem ae_summable (hI : ∀ n, Integrable (X n) μ)
    (hS : Summable (fun n => ∫ ω, |X n ω| ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun n => X n ω) := by
  filter_upwards [ae_summable_abs hI hS] with ω hω
  apply Summable.of_norm
  exact hω

/-- AE measurability suffices for the pushforward; no choice of values on the null set is needed. -/
theorem aemeasurable_circle_tsum (hI : ∀ n, Integrable (X n) μ)
    (hS : Summable (fun n => ∫ ω, |X n ω| ∂μ)) :
    AEMeasurable (fun ω => ((∑' n, X n ω : ℝ) : C)) μ := by
  apply AddCircle.measurable_mk'.comp_aemeasurable
  apply aemeasurable_of_tendsto_metrizable_ae' (f := fun N ω => ∑ n ∈ Finset.range N, X n ω)
  · intro N
    exact (Finset.range N).aemeasurable_fun_sum (fun n _ => (hI n).aemeasurable)
  · exact (ae_summable hI hS).mono (fun _ h => h.hasSum.tendsto_sum_nat)

/-- On a probability space this concrete pushforward is itself a probability. -/
theorem circleLaw_isProbability [IsProbabilityMeasure μ] (hI : ∀ n, Integrable (X n) μ)
    (hS : Summable (fun n => ∫ ω, |X n ω| ∂μ)) :
    IsProbabilityMeasure (μ.map (fun ω => ((∑' n, X n ω : ℝ) : C))) :=
  Measure.isProbabilityMeasure_map (aemeasurable_circle_tsum hI hS)

/-- The norm on the quotient cannot exceed the absolute norm upstairs. -/
theorem circle_firstMoment_le (hI : ∀ n, Integrable (X n) μ)
    (hS : Summable (fun n => ∫ ω, |X n ω| ∂μ)) :
    (∫ z : C, ‖z‖ ∂(μ.map (fun ω => ((∑' n, X n ω : ℝ) : C)))) ≤
      ∑' n, ∫ ω, |X n ω| ∂μ := by
  let S := fun ω => ((∑' n, X n ω : ℝ) : C)
  have hm : AEMeasurable S μ := aemeasurable_circle_tsum hI hS
  change (∫ z : C, ‖z‖ ∂μ.map S) ≤ _
  rw [integral_map hm continuous_norm.aestronglyMeasurable,
    integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable]
  have bound : (∫⁻ ω, ‖S ω‖ₑ ∂μ) ≤ ENNReal.ofReal (∑' n, ∫ ω, |X n ω| ∂μ) := by
    rw [← totalMass_eq hI hS]
    apply lintegral_mono
    intro ω
    apply le_trans _ enorm_tsum_le_tsum_enorm
    exact enorm_le_iff_norm_le.mpr QuotientAddGroup.norm_mk_le_norm
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun n => integral_nonneg (fun ω => abs_nonneg (X n ω))))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top bound

/-- Small first moments imply weak convergence to the unit-circle point mass at zero. -/
theorem tendsto_dirac_zero_of_firstMoment (σ : ℕ → ProbabilityMeasure C)
    (h : Tendsto (fun j => ∫ z : C, ‖z‖ ∂(σ j : Measure C)) atTop (𝓝 0)) :
    Tendsto σ atTop (𝓝 (⟨Measure.dirac (0 : C), inferInstance⟩ : ProbabilityMeasure C)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f _ hf
  obtain ⟨L, hL⟩ := hf
  change Tendsto _ _ (𝓝 (∫ z, f z ∂Measure.dirac (0 : C)))
  rw [integral_dirac]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun j => (L : ℝ) * ∫ z : C, ‖z‖ ∂(σ j : Measure C))
  · intro j
    let ν := (σ j : Measure C)
    have hfi : Integrable f ν :=
      hL.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hni : Integrable (fun z : C => ‖z‖) ν :=
      continuous_norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      ‖(∫ z, f z ∂ν) - f 0‖ = ‖∫ z, f z - f 0 ∂ν‖ := by
        rw [integral_sub hfi (integrable_const _), integral_const]; simp [ν]
      _ ≤ ∫ z, ‖f z - f 0‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (L : ℝ) * ‖z‖ ∂ν := by
        apply integral_mono (hfi.sub (integrable_const _)).norm (hni.const_mul _)
        intro z
        simpa only [dist_eq_norm, sub_zero] using hL.dist_le_mul z 0
      _ = _ := integral_const_mul _ _
  · simpa only [mul_zero] using h.const_mul (L : ℝ)

end TwoStrips.SeriesMoment
