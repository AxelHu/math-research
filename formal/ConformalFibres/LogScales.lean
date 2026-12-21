import ConformalFibres.LogDimension

/-! Read exact local dimension on any radii with the same log scale as
the geometric sequence r^n. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

structure LogScales (r : ℝ≥0∞) (u : ℕ → ℝ≥0∞) : Prop where
  finite : ∀ n, u n ≠ ∞
  shrink : Tendsto (fun n => (u n).toReal) atTop (𝓝[>] 0)
  same : Tendsto (fun n => Real.log (u n).toReal / ((n : ℝ) * Real.log r.toReal))
    atTop (𝓝 1)

variable {r : ℝ≥0∞} {u : ℕ → ℝ≥0∞}

theorem log_scale_signs (hr : 0 < r) (hr' : r < 1) :
    0 < r.toReal ∧ Real.log r.toReal < 0 := by
  have hf := (hr'.trans ENNReal.one_lt_top).ne
  have hp := ENNReal.toReal_pos hr.ne' hf
  exact ⟨hp, Real.log_neg hp (by simpa using
    (ENNReal.toReal_lt_toReal hf ENNReal.one_ne_top).mpr hr')⟩

theorem scale_log_comparison {z : ℝ≥0∞} {n : ℕ} (hr : 0 < r) (hr' : r < 1)
    (hz : 0 < z) (hz' : z ≠ ∞) (hn : 0 < n) (a : ℝ) :
    ((r ^ a) ^ n ≤ z ↔ Real.log z.toReal / ((n : ℝ) * Real.log r.toReal) ≤ a) ∧
    (z ≤ (r ^ a) ^ n ↔ a ≤ Real.log z.toReal / ((n : ℝ) * Real.log r.toReal)) := by
  obtain ⟨hp, hl⟩ := log_scale_signs hr hr'
  have hneg : (n : ℝ) * Real.log r.toReal < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hl
  have hf := (hr'.trans ENNReal.one_lt_top).ne
  have hfin : (r ^ a) ^ n ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_ne_zero hr.ne' hf)
  have ht := ENNReal.toReal_pos (ENNReal.pow_ne_zero (ENNReal.rpow_pos hr hf).ne' n) hfin
  have hs := ENNReal.toReal_pos hz.ne' hz'
  rw [← ENNReal.toReal_le_toReal hfin hz', ← ENNReal.toReal_le_toReal hz' hfin,
    ← Real.log_le_log_iff ht hs, ← Real.log_le_log_iff hs ht,
    ENNReal.toReal_pow, ← ENNReal.toReal_rpow, Real.log_pow, Real.log_rpow hp,
    div_le_iff_of_neg hneg, le_div_iff_of_neg hneg, mul_left_comm]
  exact ⟨Iff.rfl, Iff.rfl⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ}

theorem ExactDimension.scales (hex : ExactDimension μ s)
    (hr : 0 < r) (hr' : r < 1) (hs : LogScales r u) :
    ∀ᵐ x ∂μ, (∀ a : ℝ, s < a → ∀ᶠ n : ℕ in atTop,
        (r ^ a) ^ n ≤ μ (closedEBall x (u n))) ∧
      (∀ a : ℝ, a < s → ∀ᶠ n : ℕ in atTop,
        μ (closedEBall x (u n)) ≤ (r ^ a) ^ n) := by
  unfold ExactDimension at hex
  have hsmall : ∀ᶠ n in atTop, (u n).toReal < 1 :=
    (tendsto_nhds_of_tendsto_nhdsWithin hs.shrink).eventually_lt_const zero_lt_one
  have hpos : ∀ᶠ n in atTop, 0 < (u n).toReal :=
    hs.shrink.eventually self_mem_nhdsWithin
  filter_upwards [hex, (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae)]
    with x hx hx'
  have he := (hx.comp hs.shrink).mul hs.same
  rw [mul_one] at he
  have hnorm : Tendsto (fun n : ℕ =>
      Real.log (μ (closedEBall x (u n))).toReal / ((n : ℝ) * Real.log r.toReal))
      atTop (𝓝 s) := by
    refine he.congr' ?_
    filter_upwards [hsmall, hpos] with n hn hn'
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (Real.log_neg hn' hn).ne,
      ← Metric.closedEBall_ofReal hn'.le, ENNReal.ofReal_toReal (hs.finite n)]
  have hmass : ∀ᶠ n in atTop, 0 < μ (closedEBall x (u n)) := by
    filter_upwards [hpos] with n hn
    have hb := (Measure.mem_support_iff_forall x).mp hx' _ (closedBall_mem_nhds x hn)
    rwa [← closedEBall_ofReal hn.le, ENNReal.ofReal_toReal (hs.finite n)] at hb
  constructor
  · intro a ha
    filter_upwards [hmass, eventually_gt_atTop 0, hnorm.eventually_lt_const ha]
      with n hn hn' hn''
    exact (scale_log_comparison hr hr' hn (measure_ne_top μ _) hn' a).1.mpr hn''.le
  · intro a ha
    filter_upwards [hmass, eventually_gt_atTop 0, hnorm.eventually_const_lt ha]
      with n hn hn' hn''
    exact (scale_log_comparison hr hr' hn (measure_ne_top μ _) hn' a).2.mpr hn''.le

end ConformalFibres
