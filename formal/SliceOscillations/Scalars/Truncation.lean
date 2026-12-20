import SliceOscillations.Scalars.Kernels
import SliceOscillations.Scalars.Distance

/-! The tail of the reciprocal density is a measurable phase error.
It tends to zero at every direction, without any uniform lower density bound. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Truncation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Kernels

theorem tail_nonnegative (j : ℕ) (x : Torus) : 0 ≤ tail j x :=
  integral_nonneg fun _ => le_max_right _ _

theorem cut_integrable (j : ℕ) (x : Torus) :
    Integrable (fun y => max (reciprocal x y - (j:ℝ)) 0) (projected x) :=
  ((Kernels.integrable x).sub (integrable_const _)).sup (integrable_const _)

theorem decay (x : Torus) : Tendsto (fun j => tail j x) atTop (𝓝 0) := by
  have z : (0:ℝ) = ∫ _ : ℝ, (0:ℝ) ∂projected x := by simp
  rw [z]
  unfold tail
  refine tendsto_integral_of_dominated_convergence (reciprocal x)
    (fun j => (cut_integrable j x).aestronglyMeasurable) (Kernels.integrable x) ?_ ?_
  · refine fun j => ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (Kernels.nonnegative _ _)
  refine ae_of_all _ fun y => ?_
  obtain ⟨m,h⟩ := exists_nat_gt (reciprocal x y)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with j h'
  exact (max_eq_right (sub_nonpos.mpr (h.le.trans (Nat.cast_le.mpr h')))).symm

theorem error (x : Torus) (j : ℕ) (a : length x ≪ projected x)
    {f : ℝ → ℝ} (m : Measurable f) (b : ∀ z, f z ∈ Icc (0:ℝ) 1) :
    (∫ z, f z ∂length x) ≤ (j:ℝ) * (∫ z, f z ∂projected x) + tail j x := by
  have i : Integrable f (projected x) := by
    refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (b z).1]
    exact (b z).2
  have u : Integrable (fun z => reciprocal x z * f z) (projected x) := by
    refine (Kernels.integrable x).mono' ((Kernels.measurable x).mul m).aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Kernels.nonnegative _ _) (b z).1)]
    exact mul_le_of_le_one_right (Kernels.nonnegative _ _) (b z).2
  rw [← integral_rnDeriv_smul a,← integral_const_mul,tail,
    ← integral_add (i.const_mul _) (cut_integrable j x)]
  refine integral_mono u ((i.const_mul _).add (cut_integrable j x)) fun z => ?_
  change reciprocal x z * f z ≤ (j:ℝ) * f z + max (reciprocal x z - (j:ℝ)) 0
  by_cases h : reciprocal x z ≤ j
  · exact (mul_le_mul_of_nonneg_right h (b z).1).trans
      (le_add_of_nonneg_right (le_max_right _ _))
  have r := mul_le_of_le_one_right (sub_nonneg.mpr (le_of_not_ge h)) (b z).2
  exact (show reciprocal x z * f z ≤ (j:ℝ)*f z + (reciprocal x z - (j:ℝ)) by linarith).trans
    (add_le_add_right (le_max_left _ _) _)

end SliceOscillations.Scalars.Truncation
