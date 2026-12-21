import FlatEndpoints.Arc
import FlatEndpoints.Density

/-! Positive density of zero Fourier samples on every integer progression. -/

noncomputable section

open Real Filter Topology Set MeasureTheory Metric

namespace FlatEndpoints

theorem sum_transform (μ β : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure β]
    (z : ℂ) :
    ∫ p, Complex.exp (frequency (p.1 + p.2) * z) ∂μ.prod β =
      transform μ z * transform β z := by
  refine Eq.trans ?_ (integral_prod_mul (μ := μ) (ν := β)
    (fun x ↦ Complex.exp (frequency x * z)) (fun y ↦ Complex.exp (frequency y * z)))
  apply integral_congr_ae
  filter_upwards with p
  rw [← Complex.exp_add]
  congr 1
  unfold frequency
  push_cast
  ring

theorem log_sublinear {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 1 + log N ≤ a * N / 2 := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (4 / a)),
    ht.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < a / 4 by positivity))]
    with n hn he
  rw [div_le_iff₀ ha] at hn
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at he
  linarith only [he, hn, le_abs_self (log n)]

theorem progression (μ β : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure β]
    {K : Set ℝ} (hK : IsCompact K) (hv : volume K = 0) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (hprod : ∀ n : ℕ, 0 < n →
      ∫ p, Complex.exp (frequency (p.1 + p.2) * n) ∂μ.prod β = 0)
    {q : ℕ} (hq : 0 < q) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
      d * N ≤ (zeroCount (fun n ↦ transform β (↑(q * n))) N : ℝ) := by
  obtain ⟨c, a, ha, ha', hs'⟩ := gap hK hv q
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (measurable_roll q c).aemeasurable
  have hr : ∀ᵐ x ∂μ.map (roll q c), 2 * |x| ≤ 1 - a := by
    rw [ae_map_iff (measurable_roll q c).aemeasurable
      (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [hs] with x hx
    exact hs' x hx
  have he : ∀ n : ℕ, 0 < n →
      transform β (↑(q * n)) * transform (μ.map (roll q c)) n = 0 := by
    intro n hn
    have hh := hprod (q * n) (Nat.mul_pos hq hn)
    rw [sum_transform] at hh
    rw [roll_transform, mul_left_comm, mul_comm (transform β _), hh, mul_zero]
  have hlog := log_pos ((one_lt_div ha).mpr (show a < 4 by linarith))
  refine ⟨a / (4 * log (4 / a)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, log_sublinear ha] with N hN hlarge
  exact density_bound ha ha' hr he hN hlarge

end FlatEndpoints
