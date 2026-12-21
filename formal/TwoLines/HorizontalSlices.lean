import TwoLines.LocalDimension

/-!
# Horizontal slices through a square

An arbitrary translate cuts at most twice the normalized radius out
of a horizontal segment. For nearby translates at the same height the
cut is an interior interval and has exactly that mass.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {u v : ℂ}

def abscissa (u v z y : ℂ) := (z.re - y.re - u.re) / (v.re - u.re)

theorem abscissa_continuous (u v z : ℂ) : Continuous (abscissa u v z) := by
  unfold abscissa
  fun_prop

theorem horizontal_den (hne : u ≠ v) (him : u.im = v.im) : v.re - u.re ≠ 0 :=
  sub_ne_zero.mpr fun h => hne (Complex.ext h.symm him)

theorem horizontal_dist (him : u.im = v.im) : maxDist u v = |v.re-u.re| := by
  simp [maxDist, him]

theorem abscissa_at (hne : u ≠ v) (him : u.im = v.im) (x : ℂ) (a : ℝ) :
    abscissa u v (x + along u v a) x = a := by
  simp only [abscissa, along, Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
  field_simp [horizontal_den hne him]
  ring

theorem recenter_at (hne : u ≠ v) (him : u.im = v.im) {x y : ℂ}
    (hy : y.im = x.im) (a : ℝ) :
    y + along u v (abscissa u v (x + along u v a) y) = x + along u v a := by
  apply Complex.ext
  · simp only [abscissa, along, Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
    field_simp [horizontal_den hne him]
    ring
  · simp [along, him, hy]

theorem chord_real_error (hne : u ≠ v) (him : u.im = v.im)
    (z y : ℂ) (b : ℝ) :
    |((y + along u v b) - z).re| = |b - abscissa u v z y| * maxDist u v := by
  rw [horizontal_dist him, ← abs_mul]
  congr 1
  simp only [abscissa, along, Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
  field_simp [horizontal_den hne him]
  ring

theorem slice_upper (hne : u ≠ v) (him : u.im = v.im) (z y : ℂ) (q : ℝ) :
    segmentLaw u v ((fun w => y + w) ⁻¹' window z (q * maxDist u v)) ≤
    ENNReal.ofReal (2*q) := by
  have hm : MeasurableSet ((fun w => y + w) ⁻¹' window z (q * maxDist u v)) :=
    (window_closed _ _).measurableSet.preimage (measurable_const.add measurable_id)
  rw [segmentLaw_apply u v hm]
  let a := abscissa u v z y
  have he : volume (Icc (a-q) (a+q)) = ENNReal.ofReal (2*q) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [← he]
  apply measure_mono
  rintro b ⟨hb, -⟩
  have h := (mem_window.mp (show y + along u v b ∈ window z (q * maxDist u v) from hb)).1
  rw [chord_real_error hne him, mul_le_mul_iff_left₀ (maxDist_pos hne)] at h
  change |b-a| ≤ q at h
  rcases abs_le.mp h with ⟨h₁, h₂⟩
  exact ⟨by linarith, by linarith⟩

theorem window_translate (y z : ℂ) (r : ℝ) :
    (fun w => y + w) ⁻¹' window (y + z) r = window z r := by
  ext w
  simp only [mem_preimage, window, mem_setOf, maxDist, add_sub_add_left_eq_sub]

theorem slice_exact (hne : u ≠ v) (him : u.im = v.im) {x y : ℂ} (hy : y.im = x.im)
    {a q : ℝ} (hq : 0 < q) (hl : q ≤ abscissa u v (x + along u v a) y)
    (hr : abscissa u v (x + along u v a) y + q ≤ 1) :
    segmentLaw u v ((fun w => y + w) ⁻¹' window (x + along u v a) (q * maxDist u v)) =
    ENNReal.ofReal (2*q) := by
  rw [← recenter_at hne him hy a, window_translate]
  exact segmentLaw_window hne hq hl hr

end
end TwoLines
