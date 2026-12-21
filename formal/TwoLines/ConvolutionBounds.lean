import TwoLines.HorizontalSlices

/-!
# Local linear bounds for convolution with length

Only finiteness of the vertical projection of the support is required.
The lower bound may depend on the point.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {u v : ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

theorem convolution_window (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (z : ℂ) (r : ℝ) :
    (μ ∗ ν) (window z r) = ∫⁻ y, ν ((fun w => y + w) ⁻¹' window z r) ∂μ := by
  have hs := (window_closed z r).measurableSet
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (hs.preimage measurable_add)]
  rfl

theorem convolution_window_upper (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hne : u ≠ v) (him : u.im = v.im) (z : ℂ) (q : ℝ) :
    (μ ∗ segmentLaw u v) (window z (q * maxDist u v)) ≤ ENNReal.ofReal (2*q) := by
  rw [convolution_window]
  refine le_trans (lintegral_mono fun y => slice_upper hne him z y q) ?_
  rw [lintegral_const, measure_univ, mul_one]

omit [IsProbabilityMeasure μ] in
theorem interior_slice_region (hne : u ≠ v) (him : u.im = v.im)
    (hK : (Complex.im '' μ.support).Finite) {x : ℂ} (hx : x ∈ μ.support)
    {a τ : ℝ} (ha : a ∈ Ioo τ (1-τ)) :
    ∃ V : Set ℂ, MeasurableSet V ∧ 0 < μ V ∧
      ∀ y ∈ μ.support, y ∈ V →
        y.im = x.im ∧ abscissa u v (x + along u v a) y ∈ Ioo τ (1-τ) := by
  let bad := (Complex.im '' μ.support) \ {x.im}
  let V := Complex.im ⁻¹' badᶜ ∩ abscissa u v (x + along u v a) ⁻¹' Ioo τ (1-τ)
  have ho : IsOpen V := ((hK.diff (t := {x.im})).isClosed.isOpen_compl.preimage
    Complex.continuous_im).inter (isOpen_Ioo.preimage (abscissa_continuous _ _ _))
  have hv : x ∈ V := by
    refine ⟨fun h => h.2 rfl, ?_⟩
    rw [mem_preimage, abscissa_at hne him]
    exact ha
  refine ⟨V, ho.measurableSet, (Measure.mem_support_iff_forall x).mp hx V (ho.mem_nhds hv),
    fun y hy hy' => ⟨?_, hy'.2⟩⟩
  by_contra h
  exact hy'.1 ⟨mem_image_of_mem _ hy, h⟩

theorem convolution_window_lower (hne : u ≠ v) (him : u.im = v.im)
    (hK : (Complex.im '' μ.support).Finite) {x : ℂ} (hx : x ∈ μ.support)
    {a τ : ℝ} (ha : a ∈ Ioo τ (1-τ)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ q : ℝ, 0 < q → q ≤ τ →
      ENNReal.ofReal (2*q) * c ≤
      (μ ∗ segmentLaw u v) (window (x + along u v a) (q * maxDist u v)) := by
  obtain ⟨V, hm, hp, hs⟩ := interior_slice_region hne him hK hx ha
  refine ⟨μ V, hp, measure_ne_top _ _, ?_⟩
  intro q hq hτ
  rw [← lintegral_indicator_const hm, convolution_window]
  apply lintegral_mono_ae
  filter_upwards [μ.support_mem_ae] with y hy
  by_cases hv : y ∈ V
  · rcases hs y hy hv with ⟨he, hl, hr⟩
    rw [indicator_of_mem hv, slice_exact hne him he hq (hτ.trans hl.le) (by linarith)]
  · rw [indicator_of_notMem hv]
    exact zero_le _

theorem convolution_local (hne : u ≠ v) (him : u.im = v.im)
    (hK : (Complex.im '' μ.support).Finite) {x : ℂ} (hx : x ∈ μ.support)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    Tendsto (localRatio (μ ∗ segmentLaw u v) (x + along u v a)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_between (lt_min ha.1 (sub_pos.mpr ha.2))
  obtain ⟨hl, hr⟩ := lt_min_iff.mp hτ'
  obtain ⟨c, hc, hf, h⟩ :=
    convolution_window_lower hne him hK hx (show a ∈ Ioo τ (1-τ) from ⟨hl, by linarith⟩)
  have hd := maxDist_pos hne
  have hp : 0 < 2 / maxDist u v := by positivity
  apply localRatio_limit_of_linear (mul_pos hp (ENNReal.toReal_pos hc.ne' hf)) hp
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr' : Tendsto (fun r : ℝ => r / maxDist u v) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.div_const (maxDist u v)
  filter_upwards [self_mem_nhdsWithin, hr'.eventually (gt_mem_nhds hτ)] with r h₁ h₂
  have hq := div_pos (show 0 < r from h₁) hd
  have hl' := h _ hq (le_of_lt h₂)
  have hu' := convolution_window_upper μ hne him (x + along u v a) (r / maxDist u v)
  rw [div_mul_cancel₀ _ hd.ne'] at hl' hu'
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) hl'
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hu
  rw [measureReal_def]
  exact ⟨(le_of_eq (by ring)).trans hh,
    hu.trans (le_of_eq (by ring))⟩

end
end TwoLines
