import ConditionalPowers.BandConvolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The mass of the physical cell and the frequency Jacobian in the
local band argument cancel exactly, before the transverse estimate. -/
noncomputable section
namespace ConditionalPowers.SpatialBand
open MeasureTheory Set Metric
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Cauchy–Schwarz on a restricted measure, stated for arbitrary
measurable nonnegative integrands and allowing the zero-mass case. -/
theorem cs_integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : Y→ℝ≥0∞) (hf : AEMeasurable f μ) :
    (∫⁻ y,f y ∂μ) ≤ ((∫⁻ y,(f y)^2 ∂μ) * μ univ)^(1/2:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b:=1))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ))]
  simpa only [Pi.mul_apply,Pi.one_apply,mul_one,ENNReal.one_rpow,lintegral_one,ENNReal.rpow_ofNat,one_pow] using h

/-- Substitution at positive scale with the exact Haar Jacobian. -/
theorem dilation_energy (f : V→ℝ≥0∞) (hf : Measurable f)
    {M : ℝ} (hM : 0<M) :
    (∫⁻ ξ, f ξ) =
      ENNReal.ofReal (M^Module.finrank ℝ V) * ∫⁻ z, f (M • z) := by
  have hm : Measurable (fun z : V => M • z) :=
    (continuous_const.smul continuous_id).measurable
  rw [← lintegral_map hf hm,Measure.map_addHaar_smul _ hM.ne',
    abs_of_nonneg (by positivity),lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (pow_ne_zero _ hM.ne'),
    ENNReal.ofReal_one,one_mul]

/-- The exact volume scaling of a ball centered anywhere, with no
dimension-dependent reduction hidden in the statement. -/
theorem closedBall_volume_scaled (c : V) (r : ℝ) {M : ℝ} (hM : 0<M) :
    volume (closedBall c (r/M)) =
      (ENNReal.ofReal (M^Module.finrank ℝ V))⁻¹ * volume (closedBall (0:V) r) := by
  let S := closedBall (0:V) r
  have hMe : Measurable (fun x : V => M • x) :=
    (continuous_const.smul continuous_id).measurable
  have EqS : (fun x : V => M • x) ⁻¹' S = closedBall 0 (r/M) := by
    ext x
    simp only [S,mem_preimage,mem_closedBall,dist_zero_right,norm_smul_of_nonneg hM.le]
    rw [le_div_iff₀ hM,mul_comm]
  have tr : MeasurePreserving (fun x : V => x-c) volume volume := measurePreserving_sub_right _ c
  have EqT : (fun x : V => x-c) ⁻¹' closedBall 0 (r/M) = closedBall c (r/M) := by
    ext x
    simp only [mem_preimage,mem_closedBall,dist_eq_norm,sub_zero]
  calc
    _ = (volume : Measure V).map (fun x => x-c) (closedBall 0 (r/M)) := by
      rw [Measure.map_apply tr.measurable isClosed_closedBall.measurableSet,EqT]
    _ = volume (closedBall (0:V) (r/M)) := by rw [tr.map_eq]
    _ = (volume : Measure V).map (fun x => M • x) S := by
      rw [Measure.map_apply hMe isClosed_closedBall.measurableSet,EqS]
    _ = _ := by
      rw [Measure.map_addHaar_smul _ hM.ne',Measure.smul_apply,smul_eq_mul,abs_of_nonneg (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity)]

/-- Inside each cell, Cauchy–Schwarz pays exactly the reciprocal
square root of the frequency Jacobian. The exterior tail remains
separate. This works for the actual smoothed density when supplied
with its exact Plancherel equality. -/
theorem spatial_cell (u : V→ℂ) (hu : Measurable u) (c : V) (r : ℝ) {M : ℝ} (hM : 0<M)
    (F : V→ℝ≥0∞) (hF : Measurable F)
    (hPlancherel : (∫⁻ x, ‖u x‖ₑ^2) = ∫⁻ ξ,F ξ) :
    (∫⁻ x, ‖u x‖ₑ) ≤ (∫⁻ x in (closedBall c (r/M))ᶜ, ‖u x‖ₑ) +
      ((volume (closedBall (0:V) r)) * ∫⁻ z,F (M • z))^(1/2:ℝ) := by
  let S := closedBall c (r/M)
  let J := ENNReal.ofReal (M^Module.finrank ℝ V)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hJp : J≠0 := by dsimp only [J]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hJf : J≠∞ := ENNReal.ofReal_ne_top
  rw [← lintegral_add_compl _ hS,add_comm]
  refine add_le_add le_rfl ?_
  have H := cs_integral ((volume : Measure V).restrict S) (fun x => ‖u x‖ₑ)
    hu.enorm.aemeasurable
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  apply H.trans
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  calc
    _ ≤ (∫⁻ x, ‖u x‖ₑ^2) * volume S :=
      mul_le_mul_left (setLIntegral_le_lintegral _ _) _
    _ = _ := by
      rw [hPlancherel,dilation_energy F hF hM,show volume S=J⁻¹*volume (closedBall (0:V) r)
        from closedBall_volume_scaled c r hM]
      change (J * _)*(J⁻¹*_) = _
      rw [mul_mul_mul_comm,ENNReal.mul_inv_cancel hJp hJf,one_mul,mul_comm]

end ConditionalPowers.SpatialBand
