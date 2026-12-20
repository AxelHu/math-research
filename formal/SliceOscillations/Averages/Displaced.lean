import SliceOscillations.Averages.Windows
import SliceOscillations.Averages.ActualDensity
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Moving the centre by a fixed multiple of the contraction scale
preserves the square bound. The unweighted limit uses a Vitali family
whose balls permit the same bounded displacement. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Displaced

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant Centred AveragedEnergy Regularized Projection Decay Shells

def centre (a : ℝ) (n : ℕ) (y : ℝ) := y + -(a * radius n)

def shift (a : ℝ) (n : ℕ) (z : ℝ × ℝ) := (z.1,centre a n z.2)

def width (t : ℝ) (n : ℕ) := 2 * t * radius n

theorem width_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < width t n :=
  mul_pos (by positivity) (rad_pos n)

theorem preserves (a : ℝ) (n : ℕ) : MeasurePreserving (shift a n) plane plane := by
  exact MeasurePreserving.prod (MeasurePreserving.id angles)
    (measurePreserving_add_right volume (-(a * radius n)))

theorem vanish {h : Stream → ℝ} (m : Mark h) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂plane, Tendsto (fun n =>
      densityAt (suffix n h) (width t n) (shift a n z)) atTop (𝓝 0) := by
  have c : 0 ≤ 2*t := by positivity
  have pos := FiniteKernel.pos c
  have me (n : ℕ) := measurable_density (from_mark m n) (width t n)
  refine Decay.series (fun n => (me n).comp (preserves a n).measurable)
    (by positivity : 0 ≤ 9 * (1 + FiniteKernel.factor (2*t))) (fun n => ?_)
  have change := (preserves a n).lintegral_comp ((me n).pow_const 2).ennreal_ofReal
  refine change.trans_le ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (density_integrable (from_mark m n) (width_pos ht n)) (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Windows.integrated m (width_pos ht n) c le_rfl)

theorem radius_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => t * radius n) atTop (𝓝[>] 0) := by
  have z : Tendsto radius atTop (𝓝 0) := by
    have a := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (125:ℝ)⁻¹) (by norm_num)
    simpa only [radius,scale,inv_pow] using a
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => mul_pos ht (rad_pos n)⟩
  simpa only [mul_zero] using z.const_mul t

theorem limit (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y ∂volume, Tendsto
      (fun n => SignedImage.ratioAt ν (centre a n y) (t * radius n))
      atTop (𝓝 ((ν.rnDeriv volume y).toReal)) := by
  let V := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) (|a|/t)
  filter_upwards [V.ae_tendsto_rnDeriv ν,Measure.rnDeriv_lt_top ν volume] with y h hf
  have close : ∀ᶠ n in atTop, y ∈ closedBall (centre a n y) (|a|/t * (t * radius n)) := by
    refine Eventually.of_forall fun n => ?_
    rw [mem_closedBall,Real.dist_eq,centre,← sub_eq_add_neg,sub_sub_cancel,
      abs_mul,abs_of_pos (rad_pos n),← mul_assoc,div_mul_cancel₀ _ ht.ne']
  have g := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt
    volume (fun n => centre a n y) _ (radius_zero ht) close
  exact (ENNReal.tendsto_toReal hf.ne).comp (h.comp g)

end SliceOscillations.Averages.Displaced
