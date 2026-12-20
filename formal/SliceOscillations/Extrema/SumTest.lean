import SliceOscillations.Extrema.Range

/-! The sum of the observed coordinates detects the two extreme
window laws. Its angular target is the number of coordinates times the
mean projection length for every lag tuple. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.SumTest

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows Averages.Maximal TestBounds

variable {d : ℕ}

def total : Test d := fun w => ∑ j, w.2 j

theorem continuous : Continuous (total (d := d)) :=
  continuous_finset_sum _ fun j _ => (continuous_apply j).comp continuous_snd

theorem increasing : Increasing (total (d := d)) :=
  fun _ _ _ _ h => Finset.sum_le_sum fun j _ => h j

theorem flat : Lower.flat (total (d := d)) = 0 := by
  simp [Lower.flat,ErgodicMean.mean,total]

theorem nonnegative {a : ℕ → ℝ} (h : ∀ i, 0 ≤ a i)
    (v : Circle) (l : Fin d → ℕ) (s n : ℕ) :
    0 ≤ sample v a total l s n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _)

theorem observed (a : ℕ → ℝ) (v : Circle) (l : Fin d → ℕ) (s n : ℕ) :
    sample v a total l s n = ∑ j, BlockMath.block a (s+l j) n := by
  unfold sample total BlockMath.block avg Windows.read
  simp only [Nat.add_assoc,← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem predicted (l : Fin d → ℕ) :
    WindowLaw.joint l total = (d:ℝ) * Angles.value id := by
  let f := fun j x => Angles.phase (x + l j • Rotation.shift)
  have g (j : Fin d) : Integrable (f j) volume :=
    Integrable.of_bound (Angles.phase_meas.comp
      (measurable_id.add measurable_const)).aestronglyMeasurable
      25 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Statistics.nonneg _)]
        exact (Angles.bound _).2)
  have shift (j : Fin d) : (∫ x, f j x) = ∫ x, Angles.phase x :=
    integral_add_right_eq_self Angles.phase (l j • Rotation.shift)
  have h : WindowLaw.joint l total = ErgodicMean.mean volume (fun x => ∑ j, f j x) := by
    simp only [WindowLaw.joint,total,f,Angles.phase,Rotation.step]
  have s : (∫ x, ∑ j, f j x) = ∑ _j : Fin d, ∫ x, Angles.phase x :=
    (integral_finset_sum (f := f) Finset.univ (fun j _ => g j)).trans
      (Finset.sum_congr rfl fun j _ => shift j)
  rw [h,ErgodicMean.mean,s,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_assoc,Angles.value,ErgodicMean.mean]
  rfl

end SliceOscillations.Extrema.SumTest
