import TwoLines.Dimensions
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Length on a segment and the Fubini lower bound

Every translate of a nondegenerate segment carries normalized length.
Every positive-mass Borel set for a convolution with length must have
Hausdorff dimension at least one.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal Pointwise

def along (u v : ℂ) (t : ℝ) := u + t • (v-u)

theorem along_continuous (u v : ℂ) : Continuous (along u v) := by
  unfold along
  simp only [Complex.real_smul]
  fun_prop

theorem along_segment (u v : ℂ) : segment ℝ u v = along u v '' Icc (0 : ℝ) 1 :=
  segment_eq_image' ℝ u v

theorem segment_compact (u v : ℂ) : IsCompact (segment ℝ u v) := by
  rw [along_segment]
  exact isCompact_Icc.image (along_continuous u v)

theorem along_antilipschitz {u v : ℂ} (hne : u ≠ v) :
    AntilipschitzWith ⟨‖v-u‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩ (along u v) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  rw [dist_eq_norm, dist_eq_norm, along, along, add_sub_add_left_eq_sub, Complex.real_smul,
      Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
      NNReal.coe_mk, mul_comm ‖s-t‖, inv_mul_cancel_left₀
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))]

def segmentLaw (u v : ℂ) : Measure ℂ := lengthLaw.map (along u v)

instance (u v : ℂ) : IsProbabilityMeasure (segmentLaw u v) :=
  Measure.isProbabilityMeasure_map (along_continuous u v).measurable.aemeasurable

theorem segmentLaw_apply (u v : ℂ) {S : Set ℂ} (hs : MeasurableSet S) :
    segmentLaw u v S = volume (along u v ⁻¹' S ∩ Ico (0 : ℝ) 1) := by
  rw [segmentLaw, Measure.map_apply (along_continuous u v).measurable hs, lengthLaw,
      Measure.restrict_apply' measurableSet_Ico]

theorem segmentLaw_full (u v : ℂ) : segmentLaw u v (segment ℝ u v) = 1 := by
  rw [segmentLaw_apply u v (segment_compact u v).isClosed.measurableSet, along_segment]
  have hs : Ico (0 : ℝ) 1 ⊆ along u v ⁻¹' (along u v '' Icc (0 : ℝ) 1) :=
    fun _ hx => mem_image_of_mem _ ⟨hx.1, hx.2.le⟩
  rw [inter_eq_right.mpr hs, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

theorem segmentLaw_dim_lower {u v : ℂ} (hne : u ≠ v) {S : Set ℂ}
    (hs : MeasurableSet S) (hm : 0 < segmentLaw u v S) : 1 ≤ dimH S := by
  rw [segmentLaw_apply _ _ hs] at hm
  apply (one_le_dimH_of_volume hm).trans
  apply ((along_antilipschitz hne).le_dimH_image _).trans
  apply dimH_mono
  rintro _ ⟨x, hx, rfl⟩
  exact hx.1

theorem segmentLaw_dimensions {u v : ℂ} (hne : u ≠ v) :
    dimLower (segmentLaw u v) = 1 ∧ dimUpper (segmentLaw u v) = 1 := by
  apply dimensions_eq (le_dimLower fun _ hs hm => segmentLaw_dim_lower hne hs hm)
  exact (dimUpper_le (segment_compact _ _).isClosed.measurableSet
    (segmentLaw_full u v)).trans (Real.dimH_segment hne).le

theorem conv_lower_dim (μ ν : Measure ℂ) [SFinite ν] :
    dimLower ν ≤ dimLower (μ ∗ ν) := by
  apply le_dimLower
  intro S hs hp
  by_contra! hl
  have hzero (x : ℂ) : ν ((fun y => x + y) ⁻¹' S) = 0 := by
    by_contra hne
    have h := dimLower_le
      (hs.preimage (measurable_const.add measurable_id)) (pos_of_ne_zero hne)
    have hiso := (isometry_add_left x).dimH_image ((fun y => x + y) ⁻¹' S)
    exact hl.not_ge (h.trans (hiso.symm.le.trans (dimH_mono (image_preimage_subset _ _))))
  rw [Measure.conv, Measure.map_apply measurable_add hs,
      Measure.prod_apply (hs.preimage measurable_add)] at hp
  change 0 < ∫⁻ x, ν ((fun y => x + y) ⁻¹' S) ∂μ at hp
  simp [hzero] at hp

theorem conv_full {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S T : Set ℂ} (hS : IsCompact S) (hT : IsCompact T) (hs : μ S = 1) (ht : ν T = 1) :
    (μ ∗ ν) (S + T) = 1 := by
  apply one_le_prob_iff.mp
  rw [Measure.conv, Measure.map_apply measurable_add (hS.add hT).isClosed.measurableSet]
  have hh : S ×ˢ T ⊆ (fun p : ℂ × ℂ => p.1 + p.2) ⁻¹' (S + T) :=
    fun _ h => mem_add.mpr ⟨_, h.1, _, h.2, rfl⟩
  exact le_trans (by rw [Measure.prod_prod, hs, ht, one_mul]) (measure_mono hh)

theorem conv_segment_dimensions (N : ℕ) [NeZero N] {u v : ℂ} (hne : u ≠ v)
    (him : u.im = v.im) :
    dimLower (law N ∗ segmentLaw u v) = 1 ∧ dimUpper (law N ∗ segmentLaw u v) = 1 := by
  have hd := horizontal_segment_sum
    (finite_projection (attractor_subset N) (attractor_invEq N) (attractor_nonempty N))
    (attractor_nonempty N) hne him
  have hf := conv_full (attractor_compact N) (segment_compact u v)
    (law_attractor N) (segmentLaw_full u v)
  apply dimensions_eq
  · exact (segmentLaw_dimensions hne).1.symm.le.trans (conv_lower_dim _ _)
  · exact (dimUpper_le ((attractor_compact N).add (segment_compact u v)).isClosed.measurableSet
      hf).trans hd.le

end
end TwoLines
