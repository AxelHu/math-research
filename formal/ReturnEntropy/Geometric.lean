import ReturnEntropy.Dyadic

/-! Quantitative conull grids. This file controls the probability outside the
specific grid at the start of an exponentially spaced sequence. -/
noncomputable section
namespace ReturnEntropy

open MeasureTheory Filter Real

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]

theorem geometric_grid {k : ℕ → ℕ} {u : ℕ → ℝ} {A t : ℝ}
    (hk : ∀ j, 0 < k j) (hu : Monotone u) (large : ∀ j, 1 ≤ u j)
    (grow : Tendsto u atTop atTop) (size : ∀ j, k j ≤ exp (u j))
    (hA : 0 ≤ A) (ht : 0 ≤ t) (ht' : t < 1)
    (cost : ∀ j, μ.real (missed k (radius u) j) ≤ A * t ^ j) :
    μ.real {x | k 0 • x ≠ 0} ≤ A * (1 - t)⁻¹ := by
  have geo := (hasSum_geometric_of_lt_one ht ht').mul_left A
  apply ENNReal.toReal_le_of_le_ofReal (by
    have : 0 < 1 - t := by linarith
    positivity)
  refine (grid_tail μ hk (radius_limit grow)
    (N := 0) (fun j _ => grid_spacing hu large size j)).trans ?_
  rw [← geo.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) geo.summable]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [zero_add]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (show 0 ≤ A * t ^ j by positivity)).mpr (cost j)

theorem exponential_grid {k : ℕ → ℕ} {u : ℕ → ℝ} {A B σ a : ℝ}
    (hk : ∀ j, 0 < k j) (hu : Monotone u) (large : ∀ j, 1 ≤ u j)
    (grow : Tendsto u atTop atTop) (size : ∀ j, k j ≤ exp (u j))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ σ) (ha : σ < a)
    (bound : ∀ j, depth u j ≤ B * (2 : ℝ)^j)
    (tails : ∀ j (n : ℝ), 1 ≤ n →
      μ.real {x | exp (-n) ≤ ‖k j • x‖} ≤ A * n ^ σ * ((2 : ℝ)^(-a))^j) :
    μ.real {x | k 0 • x ≠ 0} ≤ A * B^σ * (1 - (2 : ℝ)^(σ - a))⁻¹ := by
  refine geometric_grid hk hu large grow size (by positivity) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) ?_
  intro j
  have hj : 1 ≤ depth u j := by unfold depth; linarith [large (j+1)]
  refine (tails j (depth u j) hj).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) (bound j) hs) hA)
    (by positivity)).trans ?_
  rw [Real.mul_rpow hB (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (j : ℝ) σ, Real.rpow_mul_natCast (by norm_num), sub_eq_add_neg,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_pow]
  exact le_of_eq (by ring)

end ReturnEntropy
