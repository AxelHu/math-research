import ConformalFibres.Inverse
import ConformalFibres.Rates

/-! Upper local dimension from source and output ball estimates. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

open ProbabilityTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The reverse of LocalPower. In this application the exponent is positive. -/
def LocalMass (ν : Measure X) (t : ℝ≥0) : Prop :=
  ∀ᵐ x ∂ν, ∃ n : ℕ, ∀ r : ℝ≥0∞, r ≤ ((n : ℝ≥0∞) + 1)⁻¹ →
    r ^ (t : ℝ) ≤ ν (closedEBall x r)

theorem all_small_mass {ν : Measure X} {x : X} {r : ℝ≥0∞} {u t : ℝ≥0}
    (hr : 0 < r) (hr' : r < 1) (htu : u < t)
    (hx : ∀ᶠ n : ℕ in atTop, (r ^ (u : ℝ)) ^ n ≤ ν (closedEBall x (r ^ n))) :
    ∃ n : ℕ, ∀ s : ℝ≥0∞, s ≤ ((n : ℝ≥0∞) + 1)⁻¹ →
      s ^ (t : ℝ) ≤ ν (closedEBall x s) := by
  have hcost : r ^ (t : ℝ) * 1 < r ^ (u : ℝ) := by
    rw [mul_one]
    exact ENNReal.rpow_lt_rpow_of_exponent_gt hr hr' htu
  have hstep := next_scale_budget hr hr' hcost one_ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.and hstep)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_inv_nat_nhds_zero.eventually
    (gt_mem_nhds (ENNReal.pow_pos hr N))).exists
  have hcut : ((n : ℝ≥0∞) + 1)⁻¹ ≤ r ^ N :=
    (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le
  refine ⟨n, ?_⟩
  intro s hs
  rcases eq_or_lt_of_le (zero_le s) with h₀ | h₀
  · subst s
    rw [ENNReal.zero_rpow_of_pos (show 0 < (t : ℝ) from lt_of_le_of_lt u.coe_nonneg htu)]
    exact zero_le _
  obtain ⟨j, hj, hj', hj''⟩ :=
    first_crossing (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr') h₀ (hs.trans hcut)
  have hleft := (hN j hj).2
  rw [one_pow, mul_one, one_mul, ← ENNReal.rpow_natCast_mul,
    mul_comm (↑(j + 1 : ℕ) : ℝ), ENNReal.rpow_mul_natCast] at hleft
  have hcomp : (r ^ j) ^ (t : ℝ) = (r ^ (t : ℝ)) ^ j := by
    rw [← ENNReal.rpow_natCast_mul, mul_comm (j : ℝ), ENNReal.rpow_mul_natCast]
  refine (ENNReal.rpow_le_rpow hj' t.coe_nonneg).trans ?_
  rw [hcomp]
  exact hleft.trans (((hN (j + 1) (by omega)).1).trans
    (measure_mono (closedEBall_subset_closedEBall hj''.le)))

theorem reverse_scale {a b δ : ℝ} {r μ₀ κ₀ ν₀ : ℝ≥0∞}
    (hr : 0 < r) (hf : r ≠ ∞) {n : ℕ}
    (hs : (r ^ a) ^ n ≤ μ₀) (ho : ν₀ ≤ (r ^ b) ^ n)
    (h : (r ^ δ) ^ n * μ₀ ≤ κ₀ * ν₀) :
    (r ^ (δ + a - b)) ^ n ≤ κ₀ := by
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.pow_ne_zero (ENNReal.rpow_pos hr hf).ne' n)
    (ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_ne_zero hr.ne' hf (y := b)))).mp
  rw [← mul_pow, ← ENNReal.rpow_add _ _ hr.ne' hf, sub_add_cancel,
    ENNReal.rpow_add _ _ hr.ne' hf, mul_pow]
  exact (mul_le_mul_right hs _).trans (h.trans (mul_le_mul_right ho _))

variable [BorelSpace X] [StandardBorelSpace X] [Nonempty X]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableEq Y]
  {σ : Measure X} [IsFiniteMeasure σ] {F : X → Y}
  {C r : ℝ≥0∞} {u v : ℕ → ℝ≥0∞}

theorem conditional_dimension_upper {s D : ℝ} {t : ℝ≥0}
    (d : ∀ n : ℕ, BallCover σ F (u n) (r ^ n) (v n) C)
    (hF : Measurable F) (hC : C ≠ ∞) (hr : 0 < r) (hr' : r < 1)
    (hDs : D ≤ s) (ht : s - D < (t : ℝ))
    (hsrc : ∀ a : ℝ, s < a → ∀ᵐ x ∂σ, ∀ᶠ n : ℕ in atTop,
      (r ^ a) ^ n ≤ σ (closedEBall x (u n)))
    (himage : ∀ b : ℝ, b < D → ∀ᵐ y ∂σ.map F, ∀ᶠ n : ℕ in atTop,
      σ.map F (closedEBall y (v n)) ≤ (r ^ b) ^ n) :
    ∀ᵐ y ∂σ.map F, LocalMass (condDistrib id F σ y) t := by
  let δ := ((t : ℝ) - (s - D)) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  have hε : r ^ δ < 1 := by
    simpa only [ENNReal.rpow_zero] using
      ENNReal.rpow_lt_rpow_of_exponent_gt hr hr' hδ
  let w : ℝ≥0 := ⟨δ + (s + δ) - (D - δ), by linarith⟩
  have hwt : w < t := by
    change δ + (s + δ) - (D - δ) < (t : ℝ)
    unfold δ
    linarith
  have h1 := ae_lower_mass d hF hC hε
  have h2 := hsrc (s + δ) (by linarith)
  filter_upwards [ae_disintegrate_source hF (h1.and h2), ae_disintegrate_graph hF,
    himage (D - δ) (by linarith)] with y hy hgraph hy'
  unfold LocalMass
  filter_upwards [hy, hgraph] with x hx hxy
  apply all_small_mass hr hr' hwt
  filter_upwards [hx.1, hx.2, hy'] with n hn hn' ho
  rw [hxy] at hn
  exact reverse_scale hr (hr'.trans ENNReal.one_lt_top).ne hn' ho hn

end ConformalFibres
