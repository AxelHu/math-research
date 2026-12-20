import TwoLines.Cylinders
import TwoLines.Law

/-!
# Finite Hausdorff content at the upper exponent

The full family of length-n words is an admissible cover. Its total
power cost is bounded uniformly in n at the critical exponent itself.
-/

namespace TwoLines

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable (N : ℕ) [NeZero N]

theorem radius_tendsto :
    Tendsto (fun n : ℕ => ENNReal.ofReal (64 * (4 * eps N)^n)) atTop (𝓝 0) := by
  have hr : 0 ≤ 4 * eps N := mul_nonneg (by norm_num) (eps_pos N).le
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one hr (by linarith [eps_le N])
  simpa using ENNReal.tendsto_ofReal (hs.const_mul 64)

theorem upper_cost (n : ℕ) :
    radix N ^ n * (64 * (4 * eps N)^n) ^ upper N = 64 ^ upper N := by
  have hr : 0 ≤ 4 * eps N := mul_nonneg (by norm_num) (eps_pos N).le
  have he : radix N * (4 * eps N) ^ upper N = 1 := by
    rw [← outer_upper, ← Real.mul_rpow (zero_lt_one.trans (one_lt_outer N)).le hr,
        outer_eps, Real.one_rpow]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) (pow_nonneg hr _),
      ← Real.rpow_pow_comm hr, mul_left_comm, ← mul_pow, he, one_pow, mul_one]

theorem cylinder_cost (n : ℕ) :
    (∑ v : Fin n → Letter N, Metric.ediam (cylinder N n v) ^ upper N) ≤
      ENNReal.ofReal (64 ^ upper N) := by
  have hr : 0 ≤ 4 * eps N := mul_nonneg (by norm_num) (eps_pos N).le
  have hc : (Fintype.card (Fin n → Letter N) : ℝ≥0∞) = ENNReal.ofReal (radix N ^ n) := by
    rw [Fintype.card_fun, Fintype.card_fin, ENNReal.ofReal_pow (radix_pos N).le]
    simp [Letter, radix, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ ∑ _v : Fin n → Letter N, ENNReal.ofReal (64 * (4 * eps N)^n) ^ upper N :=
      Finset.sum_le_sum fun v _ => ENNReal.rpow_le_rpow (cylinder_ediam N n v)
        (upper_pos N).le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (upper_pos N).le,
          ← ENNReal.ofReal_mul (pow_nonneg (radix_pos N).le _), upper_cost]

theorem upper_measure_attractor :
    Measure.hausdorffMeasure (upper N) (attractor N) ≤ ENNReal.ofReal (64 ^ upper N) := by
  have h := Measure.hausdorffMeasure_le_liminf_sum (upper N) (attractor N)
    (fun n => ENNReal.ofReal (64 * (4 * eps N)^n)) (radius_tendsto N) (cylinder N)
    (Eventually.of_forall (cylinder_ediam N)) (Eventually.of_forall (cylinder_cover N))
  exact h.trans (liminf_le_of_frequently_le (Eventually.of_forall (cylinder_cost N)).frequently)

theorem upper_dim_attractor : dimH (attractor N) ≤ ENNReal.ofReal (upper N) := by
  have h := dimH_le_of_hausdorffMeasure_ne_top
    (d := ⟨upper N, (upper_pos N).le⟩)
    ((upper_measure_attractor N).trans_lt ENNReal.ofReal_lt_top).ne
  rw [ENNReal.coe_nnreal_eq] at h
  exact h

theorem dimension_bounds :
    ENNReal.ofReal (lower N) ≤ dimH (attractor N) ∧
    dimH (attractor N) ≤ ENNReal.ofReal (upper N) :=
  ⟨lower_dim_attractor N, upper_dim_attractor N⟩

theorem dimension_1024 :
    13/25 < dimH (attractor 1024) ∧ dimH (attractor 1024) < 5/8 := by
  have hlo := (ENNReal.ofReal_lt_ofReal_iff (lower_pos 1024)).mpr lower_1024
  have hhi := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr upper_1024
  norm_num [ENNReal.ofReal_div_of_pos] at hlo hhi
  exact ⟨hlo.trans_le (lower_dim_attractor 1024), (upper_dim_attractor 1024).trans_lt hhi⟩

end
end TwoLines
