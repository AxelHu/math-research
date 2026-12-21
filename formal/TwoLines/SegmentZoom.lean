import TwoLines.Chord

/-!
# Zooming at an interior point of a straight segment

Inside the two endpoints the rescaled length becomes a scalar multiple
of the uniform probability on a fixed diameter of the unit square.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {u v : ℂ} {a q : ℝ}

theorem blow_along (hne : u ≠ v) (a b : ℝ) (hq : 0 < q) :
    blow (along u v a) (q * maxDist u v) (along u v b) =
    along (-chordDirection u v) (chordDirection u v) ((b-(a-q))/(2*q)) := by
  have h₁ := Complex.ofReal_ne_zero.mpr hq.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (maxDist_pos hne).ne'
  simp only [blow, along, chordDirection, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  field_simp
  ring

theorem recenter_mem_iff {b : ℝ} (hq : 0 < q) :
    (b-(a-q))/(2*q) ∈ Icc (0:ℝ) 1 ↔ |b-a| ≤ q := by
  have h : 0 < 2*q := by positivity
  rw [mem_Icc, le_div_iff₀ h, div_le_iff₀ h, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem chord_preimage (hne : u ≠ v) (hq : 0 < q) (hl : q ≤ a) (hr : a + q ≤ 1)
    (S : Set ℂ) :
    along u v ⁻¹' (blow (along u v a) (q * maxDist u v) ⁻¹' S ∩
      window (along u v a) (q * maxDist u v)) ∩ Icc (0:ℝ) 1 =
    (fun b => (b-(a-q))/(2*q)) ⁻¹'
      (along (-chordDirection u v) (chordDirection u v) ⁻¹' S ∩ Icc (0:ℝ) 1) := by
  ext b
  simp only [mem_inter_iff, mem_preimage, window, mem_setOf, maxDist_along,
    mul_le_mul_iff_left₀ (maxDist_pos hne), blow_along hne a b hq, recenter_mem_iff hq]
  refine and_iff_left_of_imp ?_
  rintro ⟨_, hb⟩
  rcases abs_le.mp hb with ⟨h₁, h₂⟩
  exact ⟨by linarith, by linarith⟩

theorem rawScene_chord (hne : u ≠ v) (hq : 0 < q) (hl : q ≤ a) (hr : a + q ≤ 1)
    {S : Set ℂ} (hs : MeasurableSet S) :
    (rawScene (segmentLaw u v) (along u v a) (q * maxDist u v) : Measure ℂ) S =
    ENNReal.ofReal (2*q) * segmentLaw (-chordDirection u v) (chordDirection u v) S := by
  rw [rawScene_apply _ _ _ hs, segmentLaw_apply_closed _ _
    ((hs.preimage (blow_continuous _ _).measurable).inter
      (window_closed _ _).measurableSet), chord_preimage hne hq hl hr S,
    segmentLaw_apply_closed _ _ hs]
  exact volume_recenter _ (by positivity)
    ((hs.preimage (along_continuous _ _).measurable).inter measurableSet_Icc)

theorem segmentLaw_window (hne : u ≠ v) (hq : 0 < q) (hl : q ≤ a) (hr : a + q ≤ 1) :
    segmentLaw u v (window (along u v a) (q * maxDist u v)) =
    ENNReal.ofReal (2*q) := by
  rw [← rawScene_univ, rawScene_chord hne hq hl hr MeasurableSet.univ,
    measure_univ, mul_one]

def diameterLaw (u v : ℂ) : ProbabilityMeasure ℂ :=
  ⟨segmentLaw (-chordDirection u v) (chordDirection u v), inferInstance⟩

theorem scenery_chord (hne : u ≠ v) (ha : a ∈ Ioo (0:ℝ) 1) (hq : 0 < q)
    (hl : q ≤ a) (hr : a + q ≤ 1) {t : ℝ} (ht : dyadicRadius t = q * maxDist u v) :
    scenery (segmentLaw u v) (along u v a) t = diameterLaw u v := by
  apply ProbabilityMeasure.toMeasure_injective
  ext1 S hs
  rw [scenery_apply (along_mem_support ha) _ hs, ht, segmentLaw_window hne hq hl hr,
    ← rawScene_apply _ _ _ hs, rawScene_chord hne hq hl hr hs, ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  rfl

theorem scenery_chord_eventually (hne : u ≠ v) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ t in atTop, scenery (segmentLaw u v) (along u v a) t = diameterLaw u v := by
  have hd := maxDist_pos hne
  have h : Tendsto (fun t => dyadicRadius t / maxDist u v) atTop (𝓝 0) := by
    simpa using dyadicRadius_tendsto.div_const (maxDist u v)
  filter_upwards [h.eventually (gt_mem_nhds ha.1),
    h.eventually (gt_mem_nhds (sub_pos.mpr ha.2))] with t hl hr
  exact scenery_chord hne ha (div_pos (dyadicRadius_pos t) hd)
    (le_of_lt hl) (by linarith) (div_mul_cancel₀ _ hd.ne').symm

end
end TwoLines
