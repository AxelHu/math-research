import SliceOscillations.Averages.ProjectedBoxes

/-! Express a signed projected box average as a difference of ratios
for two finite positive measures. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.SignedImage

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open AveragedEnergy Majorant ProjectedBoxes

def clip (w : Stream → ℝ) (x : Stream) := max (w x) 0

def positive (f w : Stream → ℝ) : Measure ℝ :=
  (p.withDensity (fun x => ENNReal.ofReal (clip w x))).map f

theorem negative {w : Stream → ℝ} (m : BoundedWeight w) : BoundedWeight (-w) :=
  ⟨m.1.neg,fun x => by rw [Pi.neg_apply,abs_neg]; exact m.2 x⟩

theorem clips {w : Stream → ℝ} (m : BoundedWeight w) : Integrable (clip w) p := by
  refine (integrable_const (1:ℝ)).mono'
    (m.1.max measurable_const).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,clip,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (m.2 x)) zero_le_one

theorem finite (f : Stream → ℝ) {w : Stream → ℝ} (m : BoundedWeight w) :
    IsFiniteMeasure (positive f w) := by
  have i : (∫⁻ x, ENNReal.ofReal (clip w x) ∂p) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (clips m)
      (ae_of_all _ fun _ => le_max_right _ _)]
    exact ENNReal.ofReal_ne_top
  letI := isFiniteMeasure_withDensity i
  unfold positive
  infer_instance

theorem read {f w : Stream → ℝ} (mf : Measurable f) (m : BoundedWeight w)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (positive f w).real S = ∫ x in f ⁻¹' S, clip w x ∂p := by
  rw [measureReal_def,positive,Measure.map_apply mf hs,withDensity_apply _ (mf hs),
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => show 0 ≤ clip w _ from le_max_right _ _)
      (clips m).integrableOn.aestronglyMeasurable]

theorem signed {f w : Stream → ℝ} (mf : Measurable f) (m : BoundedWeight w)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ x in f ⁻¹' S, w x ∂p) = (positive f w).real S - (positive f (-w)).real S := by
  rw [read mf m hs,read mf (negative m) hs,← integral_sub
    (clips m).integrableOn (clips (negative m)).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [clip,Pi.neg_apply]
  rcases le_total 0 (w x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

def ratioAt (ν : Measure ℝ) (y t : ℝ) :=
  (ν (closedBall y t) / volume (closedBall y t)).toReal

theorem formula {f w : Stream → ℝ} (mf : Measurable f) (m : BoundedWeight w)
    (y : ℝ) {t : ℝ} (ht : 0 < t) :
    density (2*t) f w y = ratioAt (positive f w) y t - ratioAt (positive f (-w)) y t := by
  let S := closedBall y t
  have eq : (fun x => Boxes.box (2*t) (f x) y * w x) =
      (f ⁻¹' S).indicator (fun x => (2*t)⁻¹ * w x) := by
    funext x
    have iff : y ∈ Boxes.window (2*t) (f x) ↔ x ∈ f ⁻¹' S := by
      rw [Boxes.window,show (2:ℝ)*t/2 = t by ring,
        ← Real.closedBall_eq_Icc,Set.mem_preimage,show S = closedBall y t from rfl,mem_closedBall,mem_closedBall,dist_comm]
    by_cases h : x ∈ f ⁻¹' S
    · rw [Boxes.box,Set.indicator_of_mem (iff.mpr h),Set.indicator_of_mem h]
    rw [Boxes.box,Set.indicator_of_notMem (iff.not.mpr h),zero_mul,Set.indicator_of_notMem h]
  rw [density,eq,integral_indicator (mf (show MeasurableSet S from measurableSet_closedBall)),integral_const_mul,
    signed mf m (show MeasurableSet S from measurableSet_closedBall),show S = closedBall y t from rfl,ratioAt,ratioAt,
    ENNReal.toReal_div,ENNReal.toReal_div,Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*t),measureReal_def,measureReal_def]
  ring

end SliceOscillations.Averages.SignedImage
