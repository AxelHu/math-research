import TwoLines.Scale
import TwoLines.Coding

/-!
# Quantitative recovery of a base-2N expansion

The normalized chart distance pays for a differing first digit. At a
common digit the loss under shift is at most 2250 N in chart distance.
The logarithmic exponent makes its power exactly the radix. Keeping a
uniform remainder at finite depth avoids a first-difference choice.
-/

namespace TwoLines

noncomputable section

open Set Filter Topology

variable (N : ℕ) [NeZero N]

def gauge (x y : ℝ) := ‖H (code N x) - H (code N y)‖ / (68 * eps N)

theorem gauge_nonneg (x y : ℝ) : 0 ≤ gauge N x y :=
  div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (eps_pos N).le)

theorem gauge_different {x y : ℝ} (hne : digit N x ≠ digit N y) :
    1 ≤ gauge N x y := by
  rw [gauge, code_eq N x, code_eq N y, le_div_iff₀ (mul_pos (by norm_num) (eps_pos N)),
      one_mul]
  exact H_f_separation hne (code_mem N _) (code_mem N _)

theorem gauge_same {x y : ℝ} (he : digit N x = digit N y) :
    gauge N (shift N x) (shift N y) ≤ (2250 * (N : ℝ)) * gauge N x y := by
  have h := T_norm_sub_ge (digit N y) (H_norm_box (code_mem N (shift N x))).le
    (H_norm_box (code_mem N (shift N y))).le
  rw [gauge, gauge, code_eq N x, code_eq N y, he, H_f _ (code_mem N _),
      H_f _ (code_mem N _), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (eps_pos N).le)
  have hm := mul_le_mul_of_nonneg_left h (zero_lt_one.trans (one_lt_expand N)).le
  rw [← mul_assoc, expand_eps, one_mul] at hm
  exact hm

private theorem gauge_power_same {x y : ℝ} (he : digit N x = digit N y) :
    gauge N (shift N x) (shift N y) ^ lower N ≤ radix N * gauge N x y ^ lower N := by
  have h := Real.rpow_le_rpow (gauge_nonneg N _ _) (gauge_same N he) (lower_pos N).le
  rw [Real.mul_rpow (zero_lt_one.trans (one_lt_expand N)).le (gauge_nonneg N x y),
      expand_lower] at h
  exact h

private theorem unit_dist {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    dist x y ≤ 1 := by
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem code_estimate_finite (n : ℕ) {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) :
    dist x y ≤ gauge N x y ^ lower N + (radix N)⁻¹ ^ n := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero]
    exact (unit_dist hx hy).trans (le_add_of_nonneg_left
      (Real.rpow_nonneg (gauge_nonneg N x y) _))
  | succ n ih =>
    by_cases he : digit N x = digit N y
    · have hs := ih (shift_mem N hx) (shift_mem N hy)
      have hg := gauge_power_same N he
      rw [dist_same_digit hx hy he, div_le_iff₀ (radix_pos N)]
      calc
        _ ≤ radix N * gauge N x y ^ lower N + (radix N)⁻¹ ^ n :=
          hs.trans (add_le_add_left hg _)
        _ = _ := by
          rw [pow_succ, add_mul, mul_assoc _ (radix N)⁻¹, inv_mul_cancel₀ (radix_pos N).ne',
              mul_one, mul_comm (radix N)]
    · have hg := Real.rpow_le_rpow zero_le_one (gauge_different N he) (lower_pos N).le
      rw [Real.one_rpow] at hg
      exact (unit_dist hx hy).trans (hg.trans (le_add_of_nonneg_right
        (pow_nonneg (inv_nonneg.mpr (radix_pos N).le) _)))

theorem code_estimate {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    dist x y ≤ gauge N x y ^ lower N := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (radix_pos N).le) (inv_lt_one_of_one_lt₀ (one_lt_radix N))
  have hl := tendsto_const_nhds (x := gauge N x y ^ lower N) |>.add h
  rw [add_zero] at hl
  exact ge_of_tendsto' hl fun n => code_estimate_finite N n hx hy

theorem code_injOn : Set.InjOn (code N) (Ico (0 : ℝ) 1) := by
  intro x hx y hy he
  have h := code_estimate N hx hy
  rw [gauge, he, sub_self, norm_zero, zero_div, Real.zero_rpow (lower_pos N).ne'] at h
  exact dist_le_zero.mp h

theorem code_estimate_real {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    dist x y ≤ (16 / (68 * eps N)) ^ lower N * dist (code N x) (code N y) ^ lower N := by
  apply (code_estimate N hx hy).trans
  have hd := mul_nonneg (by norm_num : (0 : ℝ) ≤ 68) (eps_pos N).le
  rw [← Real.mul_rpow (div_nonneg (by norm_num) hd) dist_nonneg, div_mul_eq_mul_div,
      dist_eq_norm]
  apply Real.rpow_le_rpow (gauge_nonneg N _ _) _ (lower_pos N).le
  exact div_le_div_of_nonneg_right (H_lipschitz (code_mem N x) (code_mem N y)) hd

end
end TwoLines
