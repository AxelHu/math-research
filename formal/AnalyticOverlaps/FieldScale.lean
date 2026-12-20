import AnalyticOverlaps.FieldBlocks

/-!
# Choosing the zoom scale once for all binary words

At depth m the zero count and the logarithmic derivative budget can
be as large as 2^m, whereas the base displacement is at most q^(m²).
A fixed number of linear symbols per binary block suffices for the
normalized comparison to converge. No lower bound on the displacement
is used.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Filter Topology

def zoomError (L σ d R D : ℝ) (m : ℕ) : ℝ :=
  4 * D * R * L ^ m + (32 * R / d) * (2 * L / σ) ^ m

/-- Numerical conditions needed on the enlarged comparison disk. -/
structure Ready (σ d R r D L q θ : ℝ) (m : ℕ) : Prop where
  nonneg : 0 ≤ θ
  small : 3 * θ ≤ 1 / 8
  room : 4 * R * L ^ m ≤ r
  separation : 4 * R * L ^ m ≤ d * σ ^ m / 4
  distortion : 2 * D * (2 * R * L ^ m) ≤ θ
  variation : 2 * ((2 : ℝ) ^ m / (d * σ ^ m / 4)) * (4 * R * L ^ m) ≤ θ
  decay : q ^ (m * m) ≤ (1 / 2 : ℝ) ^ m * (σ * L) ^ m
  inside : (1 / 2 : ℝ) ^ m ≤ R / 8

variable {σ d R r D L q : ℝ}

lemma zoomError_limit (hL : 0 < L) (hsmall : 2 * L < σ) (hσ : σ ≤ 1) :
    Tendsto (zoomError L σ d R D) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one hL.le (show L < 1 by linarith)
  have hs : 0 < σ := by linarith
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2 * L / σ by positivity) ((div_lt_one hs).mpr hsmall)
  simpa only [mul_zero, add_zero] using
    (h₁.const_mul (4 * D * R)).add (h₂.const_mul (32 * R / d))

lemma ready_eventually (hL : 0 < L) (hsmall : 2 * L < σ) (hσ : σ ≤ 1)
    (hd : 0 < d) (hR : 0 < R) (hr : 0 < r) (hD : 0 ≤ D)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    ∀ᶠ m : ℕ in atTop, Ready σ d R r D L q (zoomError L σ d R D m) m := by
  have hs : 0 < σ := by linarith
  have he : Tendsto (zoomError L σ d R D) atTop (𝓝 0) :=
    zoomError_limit hL hsmall hσ
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one hL.le (show L < 1 by linarith)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ L / σ by positivity) ((div_lt_one hs).mpr (by linarith))
  have h₃ := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have h₄ := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)
  filter_upwards [he.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 24 by norm_num)),
    (h₁.const_mul (4 * R)).eventually (gt_mem_nhds (show 4 * R * 0 < r by simpa)),
    (h₂.const_mul (4 * R)).eventually (gt_mem_nhds (show 4 * R * 0 < d / 4 by
      rw [mul_zero]; positivity)),
    h₃.eventually (gt_mem_nhds (show 0 < 1 / 2 * (σ * L) by positivity)),
    h₄.eventually (gt_mem_nhds (show 0 < R / 8 by positivity))] with m ha hb hc hf hg
  refine ⟨by unfold zoomError; positivity, by linarith, hb.le, ?_, ?_, ?_, ?_, hg.le⟩
  · rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hs m)] at hc
    exact hc.le.trans (le_of_eq (by ring))
  · unfold zoomError
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · unfold zoomError
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_pow, mul_pow]
    exact le_of_eq (by field_simp; ring)
  · rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg hq₀ _) hf.le m

lemma linear_power {a : ℝ} (ha : 0 < |a|) (hb : |a| < 1)
    (hσ : 0 < σ) :
    ∃ k : ℕ, 0 < k ∧ 0 < |a| ^ k ∧ 2 * |a| ^ k < σ := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hb
  obtain ⟨k, hk, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually (gt_mem_nhds (show 0 < σ / 2 by positivity)))).exists
  exact ⟨k, hk, pow_pos ha _, by linarith⟩

end AnalyticOverlaps.Field
