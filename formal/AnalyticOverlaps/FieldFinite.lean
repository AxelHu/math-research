import AnalyticOverlaps.FieldSample

/-!
# Turning signed motions into finite positive tests
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K : Set ℂ} {ε : ℝ}
variable {A B : MapSeq} {f : ℂ → ℂ} {T : ℕ → ℂ}

lemma relative_iff {x t y : ℂ} (ht : t ≠ 0) :
    ‖x / t - y‖ ≤ ε ↔ ‖x - t * y‖ ≤ ε * ‖t‖ := by
  rw [show x / t - y = (x - t * y) / t by field_simp, norm_div, div_le_iff₀ (norm_pos_iff.mpr ht)]

lemma Tangent.unscaled (h : Tangent Ω A T f) (hc : IsCompact K) (hk : K ⊆ Ω)
    (he : 0 < ε) : ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖A j z - z - T j * f z‖ ≤ ε * ‖T j‖ := by
  filter_upwards [h.nonzero, Metric.tendstoUniformlyOn_iff.mp (h.first K hc hk) ε he]
    with j hn hj z hz
  rw [← relative_iff hn, ← dist_eq_norm, dist_comm]
  exact (hj z hz).le

lemma real_norm_sign {z : ℂ} (h : z.im = 0) :
    z = (‖z‖ : ℂ) ∨ z = -(‖z‖ : ℂ) := by
  have he : z = (z.re : ℂ) := Complex.ext rfl h
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total 0 z.re with hp | hp
  · left
    rw [abs_of_nonneg hp]
  · right
    rw [abs_of_nonpos hp, Complex.ofReal_neg, neg_neg]

theorem TracedMotion.available (h : TracedMotion Ω φ A B T f) : Available Ω φ f := by
  intro K hc hk ε he
  have hs := h.forward.small.norm
  rw [norm_zero] at hs
  have hgood : ∀ᶠ j in atTop,
      ‖T j‖ ≤ ε ∧ (Trial Ω φ K ε ‖T j‖ f (A j) (B j) ∨
        Trial Ω φ K ε ‖T j‖ f (B j) (A j)) := by
    filter_upwards [h.real, h.forward.nonzero, hs.eventually (gt_mem_nhds he),
      h.up K hc hk ε he, h.down K hc hk ε he,
      h.forward.analytic K hc hk, h.backward.analytic K hc hk,
      h.forward.unscaled hc hk he, h.backward.unscaled hc hk he,
      h.left K hc hk, h.right K hc hk] with j hr hn hε hu hv ha hb hf hg hl hi
    refine ⟨hε.le, ?_⟩
    rcases real_norm_sign hr with ht | ht
    · left
      refine ⟨norm_pos_iff.mpr hn, ⟨ha, hu, ?_⟩, ⟨hb, hv, ?_⟩, hl, hi⟩
      · intro z hz
        rw [← ht]
        exact hf z hz
      · intro z hz
        have hh := hg z hz
        rw [norm_neg] at hh
        rw [← ht, Pi.neg_apply, mul_neg, ← neg_mul]
        exact hh
    · right
      refine ⟨norm_pos_iff.mpr hn, ⟨hb, hv, ?_⟩, ⟨ha, hu, ?_⟩, hi, hl⟩
      · intro z hz
        have hh := hg z hz
        rw [norm_neg] at hh
        rw [show (‖T j‖ : ℂ) = -T j by exact (neg_eq_iff_eq_neg.mpr ht).symm]
        exact hh
      · intro z hz
        rw [Pi.neg_apply, mul_neg, ← neg_mul, ← ht]
        exact hf z hz
  obtain ⟨j, hj, ht | ht⟩ := hgood.exists
  · exact ⟨_, _, _, hj, ht⟩
  · exact ⟨_, _, _, hj, ht⟩

end AnalyticOverlaps.Field
