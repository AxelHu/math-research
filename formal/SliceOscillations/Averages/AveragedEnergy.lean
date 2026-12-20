import SliceOscillations.Averages.Projection
import SliceOscillations.Averages.Diffuse

/-! The regularized angular kernel recovers the signed energy,
with domination independent of the box width. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.AveragedEnergy

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant Diffuse Centred

def BoundedWeight (w : Stream → ℝ) : Prop := Measurable w ∧ (∀ x, |w x| ≤ 1)

theorem from_mark {h : Stream → ℝ} (m : Mark h) (n : ℕ) : BoundedWeight (suffix n h) :=
  ⟨m.1.comp (GPProjectedCylinders.drop_meas n), fun _ => m.2.1 _⟩

theorem product {w : Stream → ℝ} (m : BoundedWeight w) (x y : Stream) :
    |w x * w y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (m.2 y)).trans (m.2 x)

def smooth (w : Stream → ℝ) (d : ℝ) (z : Stream × Stream) :=
  Projection.avg d (difference z) * (w z.1 * w z.2)

def exactEnergy (w : Stream → ℝ) :=
  ∫ z, Cancellation.kernel z.1 z.2 * (w z.1 * w z.2) ∂p.prod p

theorem limit {d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (zero : Tendsto d atTop (𝓝 0))
    {w : Stream → ℝ} (m : BoundedWeight w) :
    Tendsto (fun j => ∫ z, smooth w (d j) z ∂p.prod p) atTop (𝓝 (exactEnergy w)) := by
  unfold exactEnergy
  refine tendsto_integral_of_dominated_convergence
    (fun z => (2*Real.pi) * Cancellation.kernel z.1 z.2)
    (fun j => ?_) (Energy.integrable_kernel.const_mul _) (fun j => ?_) ?_
  · exact (((Projection.measurable_avg (d j)).comp measurable_difference).mul
      ((m.1.comp measurable_fst).mul (m.1.comp measurable_snd))).aestronglyMeasurable
  · filter_upwards [off_diagonal] with z hz
    rw [smooth,Real.norm_eq_abs,abs_mul,Cancellation.kernel,dist_eq_norm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (product m _ _)).trans
      (Projection.bound (hd j) hz)
  filter_upwards [off_diagonal] with z hz
  rw [Cancellation.kernel,dist_eq_norm]
  exact (Projection.limit hd zero hz).mul_const _

theorem signed {h : Stream → ℝ} (m : Mark h) (n : ℕ) :
    |exactEnergy (suffix n h)| ≤ 9 * Shells.ratio^n := by
  unfold exactEnergy
  simp_rw [← mul_assoc]
  exact Energy.signed m n

end SliceOscillations.Averages.AveragedEnergy
