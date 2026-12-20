import SliceOscillations.Averages.SignedImage
import SliceOscillations.Averages.Decay

/-! Actual joint density versions for signed projections of bounded marks.
The a.e. limit follows from differentiation of the two positive images.
At each fixed angle these are the Radon--Nikodym derivatives of their
absolutely continuous parts, with no assumption on the angle. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.ActualDensity

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open SignedImage AveragedEnergy Majorant Regularized Decay Centred Shells Projection

def width (j : ℕ) := 2 * r j

theorem width_pos (j : ℕ) : 0 < width j :=
  mul_pos (by norm_num) (mul_pos (by norm_num) (rad_pos j))

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have h : Tendsto r atTop (𝓝 0) := shrinks.mono_right nhdsWithin_le_nhds
  simpa only [mul_zero] using h.const_mul 2

def value (w : Stream → ℝ) (z : ℝ × ℝ) :=
  limsup (fun j => densityAt w (width j) z) atTop

theorem observable {w : Stream → ℝ} (m : BoundedWeight w) : Measurable (value w) :=
  Measurable.limsup (fun j => measurable_density m (width j))

def derivative (ν : Measure ℝ) (y : ℝ) := (ν.rnDeriv volume y).toReal

theorem differentiate (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ y ∂volume, Tendsto (fun j => ratioAt ν y (r j)) atTop (𝓝 (derivative ν y)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume,Measure.rnDeriv_lt_top ν volume]
    with y h finite
  exact (ENNReal.tendsto_toReal finite.ne).comp (h.comp shrinks)

def slope (w : Stream → ℝ) (θ y : ℝ) :=
  derivative (positive (observe θ) w) y - derivative (positive (observe θ) (-w)) y

theorem section_limit {w : Stream → ℝ} (m : BoundedWeight w) (θ : ℝ) :
    ∀ᵐ y ∂volume, Tendsto (fun j => densityAt w (width j) (θ,y)) atTop
      (𝓝 (slope w θ y)) := by
  letI := SignedImage.finite (observe θ) m
  letI := SignedImage.finite (observe θ) (negative m)
  filter_upwards [differentiate (positive (observe θ) w),
    differentiate (positive (observe θ) (-w))] with y a b
  refine (a.sub b).congr' (Eventually.of_forall fun j => ?_)
  exact (SignedImage.formula (at_angle θ) m y
    (mul_pos (by norm_num) (rad_pos j))).symm

theorem identified {w : Stream → ℝ} (m : BoundedWeight w) (θ : ℝ) :
    ∀ᵐ y ∂volume, value w (θ,y) = slope w θ y := by
  filter_upwards [section_limit m θ] with y h using h.limsup_eq

theorem actual {w : Stream → ℝ} (m : BoundedWeight w) : IsDensity w width (value w) := by
  refine ⟨observable m,?_⟩
  apply (ae_prod_iff_ae_ae (measurableSet_tendsto_fun
    (fun j => measurable_density m (width j)) (observable m))).mpr
  refine ae_of_all _ fun θ => ?_
  filter_upwards [section_limit m θ,identified m θ] with y h e
  rwa [e]

theorem decay {h : Stream → ℝ} (m : Mark h) (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (value (suffix n h) z ^ 2) ∂plane) ≤
      ENNReal.ofReal (9 * ratio^n) :=
  Decay.bound width_pos width_zero m n (actual (from_mark m n))

theorem pointwise {h : Stream → ℝ} (m : Mark h) :
    ∀ᵐ z ∂plane, Tendsto (fun n => value (suffix n h) z) atTop (𝓝 0) :=
  Decay.pointwise width_pos width_zero m (fun n => actual (from_mark m n))

end SliceOscillations.Averages.ActualDensity
