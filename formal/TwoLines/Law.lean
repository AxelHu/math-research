import TwoLines.Decoder
import TwoLines.Attractor
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Support

/-!
# The coded probability and a lower bound for every positive-mass Borel set

A positive-mass set has a positive-length set of parameters. The inverse
address map on its coded part is Hölder, so the latter has Hausdorff
dimension at least the logarithmic exponent.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

def lengthLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure lengthLaw :=
  ⟨by simp [lengthLaw, Real.volume_Ico]⟩

theorem one_le_dimH_of_volume {S : Set ℝ} (hS : 0 < volume S) : 1 ≤ dimH S := by
  have h : (1 : ℝ≥0∞) ≤ dimH S := by
    rw [← ENNReal.coe_one]
    apply le_dimH_of_hausdorffMeasure_ne_zero
    rw [NNReal.coe_one, hausdorffMeasure_real]
    exact hS.ne'
  exact h

variable (N : ℕ) [NeZero N]

def law : Measure ℂ := lengthLaw.map (code N)

instance : IsProbabilityMeasure (law N) :=
  Measure.isProbabilityMeasure_map (code_measurable N).aemeasurable

theorem law_apply {S : Set ℂ} (hS : MeasurableSet S) :
    law N S = volume (code N ⁻¹' S ∩ Ico (0 : ℝ) 1) := by
  rw [law, Measure.map_apply (code_measurable N) hS, lengthLaw,
      Measure.restrict_apply' measurableSet_Ico]

instance : NoAtoms (law N) := by
  constructor
  intro z
  rw [law_apply N (measurableSet_singleton z)]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  have hx' : code N x = z := hx.1
  have hy' : code N y = z := hy.1
  exact code_injOn N hx.2 hy.2 (hx'.trans hy'.symm)

theorem law_attractor_compl : law N (attractor N)ᶜ = 0 := by
  rw [law_apply N (attractor_compact N).isClosed.measurableSet.compl]
  have he : code N ⁻¹' (attractor N)ᶜ ∩ Ico (0 : ℝ) 1 = ∅ :=
    eq_empty_of_forall_notMem fun _ hx => hx.1 (code_mem_attractor N hx.2)
  rw [he, measure_empty]

theorem law_attractor : law N (attractor N) = 1 :=
  (prob_compl_eq_zero_iff (attractor_compact N).isClosed.measurableSet).mp (law_attractor_compl N)

theorem law_support_subset : (law N).support ⊆ attractor N :=
  Measure.support_subset_of_isClosed (attractor_compact N).isClosed
    (ae_iff.mpr (law_attractor_compl N))

def decode : ℂ → ℝ := Function.invFunOn (code N) (Ico (0 : ℝ) 1)

theorem decode_code : Set.LeftInvOn (decode N) (code N) (Ico (0 : ℝ) 1) :=
  (code_injOn N).leftInvOn_invFunOn

theorem decoder_holder {S : Set ℝ} (hS : S ⊆ Ico (0 : ℝ) 1) :
    ∃ C : ℝ≥0, HolderOnWith C ⟨lower N, (lower_pos N).le⟩ (decode N) (code N '' S) := by
  have hc : 0 ≤ (16 / (68 * eps N)) ^ lower N :=
    Real.rpow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (eps_pos N).le)) _
  refine ⟨⟨_, hc⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [decode_code N (hS hx), decode_code N (hS hy), edist_dist, edist_dist,
      ENNReal.coe_nnreal_eq, NNReal.coe_mk, NNReal.coe_mk,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (lower_pos N).le,
      ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (code_estimate_real N (hS hx) (hS hy))

theorem volume_dim_bound {S : Set ℝ} (hS : S ⊆ Ico (0 : ℝ) 1)
    (hv : 0 < volume S) : ENNReal.ofReal (lower N) ≤ dimH (code N '' S) := by
  obtain ⟨C, hc⟩ := decoder_holder N hS
  have hp : 0 < (⟨lower N, (lower_pos N).le⟩ : ℝ≥0) := lower_pos N
  have hd := hc.dimH_image_le hp
  rw [((decode_code N).mono hS).image_image] at hd
  have hb := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hp.ne'))
    (Or.inl ENNReal.coe_ne_top)).mp ((one_le_dimH_of_volume hv).trans hd)
  rw [one_mul, ENNReal.coe_nnreal_eq] at hb
  exact hb

theorem lower_dim_law {S : Set ℂ} (hS : MeasurableSet S) (hm : 0 < law N S) :
    ENNReal.ofReal (lower N) ≤ dimH S := by
  rw [law_apply N hS] at hm
  apply (volume_dim_bound N inter_subset_right hm).trans
  apply dimH_mono
  rintro _ ⟨x, hx, rfl⟩
  exact hx.1

theorem lower_dim_attractor : ENNReal.ofReal (lower N) ≤ dimH (attractor N) :=
  lower_dim_law N (attractor_compact N).isClosed.measurableSet
    (by rw [law_attractor]; exact zero_lt_one)

end
end TwoLines
