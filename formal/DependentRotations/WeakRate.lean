import DependentRotations.WeakDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power-law decay for a pair of monotone projection families
-/

noncomputable section
namespace DependentRotations
open Finset

namespace WeakFourth

/-- A positive power whenever the alternating projections converge geometrically. -/
def exponent (ρ : ℝ) : ℝ := -Real.log (decay ρ) / Real.log ((2:ℝ)^48)

variable {N : ℕ} {ρ : ℝ}

theorem exponent_pos (h : |ρ| < 1) : 0 < exponent ρ :=
  div_pos (neg_pos.mpr (Real.log_neg (decay_pos ρ) (decay_lt_one h)))
    (Real.log_pos (by norm_num))

theorem decay_eq (ρ : ℝ) : ((2:ℝ)^48)^(-exponent ρ) = decay ρ := by
  have hh : 0 < Real.log ((2:ℝ)^48) := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2^48), exponent, ← neg_div, neg_neg,
    mul_div_cancel₀ _ hh.ne', Real.exp_log (decay_pos ρ)]

theorem decay_at_depth (h : |ρ| < 1) (hN : 0 < N) :
    (decay ρ)^depth N ≤ 4096 * (N:ℝ)^(-exponent ρ) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hle := Real.rpow_le_rpow_of_nonpos hn (depth_upper N).le
    (neg_nonpos.mpr (exponent_pos h).le)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2^48), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2^48), decay_eq, pow_succ] at hle
  have hmin : (1/4096:ℝ) ≤ decay ρ := le_max_left _ _
  have ha := mul_le_mul_of_nonneg_left hmin (pow_nonneg (decay_pos ρ).le (depth N))
  linarith only [hle, ha]

end WeakFourth

open WeakFourth

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {P Q : ℕ → E →L[𝕜] E} {N : ℕ} {v : E} {y : ℕ → E} {ρ : ℝ}

/-- The pointwise approximation is needed only at the selected depth. -/
theorem Chain.power_mean (hp : Chain N P) (hq : Chain N Q) (hN : 0 < N)
    (hr : |ρ| < 1)
    (hclose : ∀ i ≤ N, ‖y i - ((P i * Q i)^depth N) v‖ ≤ ρ^depth N * ‖v‖) :
    (∑ i ∈ range N, ‖y (i+1)-y i‖^2) / N ≤
      49152 * (N:ℝ)^(-exponent ρ)*‖v‖^2 := by
  refine (hp.log_mean hq hN hclose).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [decay_at_depth hr hN]

end DependentRotations
