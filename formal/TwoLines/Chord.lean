import TwoLines.TimeLaws

/-!
# Straight chords and square boundaries
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {u v : ℂ}

theorem maxDist_pos (hne : u ≠ v) : 0 < maxDist u v := by
  by_contra! h
  rcases max_le_iff.mp h with ⟨h₁, h₂⟩
  exact hne (sub_eq_zero.mp (show v-u = 0 from Complex.ext
    (abs_nonpos_iff.mp h₁) (abs_nonpos_iff.mp h₂))).symm

def chordDirection (u v : ℂ) : ℂ := (v-u) / (maxDist u v : ℂ)

theorem chordDirection_ne_zero (hne : u ≠ v) : chordDirection u v ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hne.symm)
    (Complex.ofReal_ne_zero.mpr (maxDist_pos hne).ne')

theorem chord_endpoints_ne (hne : u ≠ v) : -chordDirection u v ≠ chordDirection u v := by
  intro he
  have hh : 2 * chordDirection u v = 0 := by
    rw [two_mul, ← neg_eq_iff_add_eq_zero, he]
  exact (mul_ne_zero (by norm_num) (chordDirection_ne_zero hne)) hh

theorem maxDist_along (u v : ℂ) (a b : ℝ) :
    maxDist (along u v a) (along u v b) = |b-a| * maxDist u v := by
  rw [along, along, maxDist, add_sub_add_left_eq_sub]
  simp only [Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im,
    smul_eq_mul, ← sub_mul, abs_mul, maxDist]
  exact (mul_max_of_nonneg _ _ (abs_nonneg (b-a))).symm

theorem along_measurableEmbedding (hne : u ≠ v) : MeasurableEmbedding (along u v) :=
  (along_continuous u v).measurableEmbedding (along_antilipschitz hne).injective

theorem along_mem_support {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    along u v a ∈ (segmentLaw u v).support := by
  rw [segmentLaw_support, along_segment]
  exact ⟨a, ⟨ha.1.le, ha.2.le⟩, rfl⟩

theorem chord_boundary_null (hne : u ≠ v) (a : ℝ) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ z ∂segmentLaw u v, maxDist (along u v a) z ≠ r := by
  rw [segmentLaw, (along_measurableEmbedding hne).ae_map_iff]
  have hd := maxDist_pos hne
  haveI : NoAtoms lengthLaw := by unfold lengthLaw; infer_instance
  filter_upwards [lengthLaw.ae_ne (a + r / maxDist u v),
    lengthLaw.ae_ne (a - r / maxDist u v)] with b h₁ h₂
  rw [maxDist_along, Ne, ← eq_div_iff hd.ne', abs_eq (div_pos hr hd).le]
  rintro (h|h)
  · exact h₁ (by linarith)
  · exact h₂ (by linarith)

theorem segmentLaw_apply_closed (u v : ℂ) {S : Set ℂ} (hs : MeasurableSet S) :
    segmentLaw u v S = volume (along u v ⁻¹' S ∩ Icc (0:ℝ) 1) := by
  rw [segmentLaw, Measure.map_apply (along_continuous _ _).measurable hs,
    lengthLaw, restrict_Ico_eq_restrict_Icc, Measure.restrict_apply' measurableSet_Icc]

theorem volume_recenter (a : ℝ) {b : ℝ} (hb : 0 < b) {S : Set ℝ}
    (hs : MeasurableSet S) :
    volume ((fun y => (y - a) / b) ⁻¹' S) = ENNReal.ofReal b * volume S := by
  have he : (fun y => (y-a) / b) ⁻¹' S =
      (fun y => y-a) ⁻¹' ((fun t => b⁻¹ * t) ⁻¹' S) := by
    ext y
    simp only [mem_preimage, div_eq_inv_mul]
  rw [he, (measurePreserving_sub_right volume a).measure_preimage
    (show NullMeasurableSet ((fun t => b⁻¹ * t) ⁻¹' S) volume from
      (hs.preimage (measurable_const.mul measurable_id)).nullMeasurableSet),
    Real.volume_preimage_mul_left (inv_ne_zero hb.ne'), inv_inv, abs_of_pos hb]

end
end TwoLines
