import DependentRotations.WeakAdjacent
import Mathlib.Data.Nat.Log

/-!
# A uniform depth for the weak fourth-variation estimate
-/

noncomputable section
namespace DependentRotations
open Finset

namespace WeakFourth

/-- The logarithmic iteration count, including depth zero at short lengths. -/
def depth (N : ℕ) := Nat.log (2^48) N

/-- The slower of the variation estimate and the pointwise error. -/
def decay (ρ : ℝ) := max (1/4096 : ℝ) (ρ^2)

variable {N : ℕ} {ρ : ℝ}

theorem depth_lower (hN : 0 < N) : ((2:ℝ)^48)^depth N ≤ (N:ℝ) := by
  unfold depth
  exact_mod_cast Nat.pow_log_le_self (2^48) hN.ne'

theorem depth_upper (N : ℕ) : (N:ℝ) < ((2:ℝ)^48)^(depth N + 1) := by
  unfold depth
  exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)^48) N

theorem decay_pos (ρ : ℝ) : 0 < decay ρ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4096) (le_max_left _ _)

theorem decay_lt_one (h : |ρ| < 1) : decay ρ < 1 := by
  refine max_lt (by norm_num) ?_
  simpa only [sq_abs, one_pow] using pow_lt_pow_left₀ h (abs_nonneg ρ) (by decide : 2 ≠ 0)

theorem variation_bound (hN : 0 < N) (ρ : ℝ) :
    8^(4*depth N) / Real.sqrt (N:ℝ) ≤ (decay ρ)^depth N := by
  have hi : (8:ℝ)^(4*depth N) / Real.sqrt (N:ℝ) ≤ (1/4096:ℝ)^depth N := by
    have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hN)
    rw [div_le_iff₀ hs, mul_comm ((1/4096:ℝ)^depth N), ← div_le_iff₀ (by positivity : (0:ℝ) < (1/4096:ℝ)^depth N)]
    apply Real.le_sqrt_of_sq_le
    rw [pow_mul, ← div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    have he : (((8:ℝ)^4 / (1/4096:ℝ))^2) = 2^48 := by norm_num
    rw [he]
    exact depth_lower hN
  exact hi.trans (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)

end WeakFourth

open WeakFourth

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {P Q : ℕ → E →L[𝕜] E} {N : ℕ} {v : E} {y : ℕ → E} {ρ : ℝ}

theorem Chain.log_mean (hp : Chain N P) (hq : Chain N Q) (hN : 0 < N)
    (hclose : ∀ i ≤ N, ‖y i - ((P i * Q i)^depth N) v‖ ≤ ρ^depth N * ‖v‖) :
    (∑ i ∈ range N, ‖y (i+1)-y i‖^2) / N ≤
      12*(decay ρ)^depth N*‖v‖^2 := by
  refine (hp.fourth_mean hq hN hclose).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_div_assoc, pow_mul ρ 2]
  have hle : (ρ^2)^depth N ≤ (decay ρ)^depth N :=
    pow_le_pow_left₀ (sq_nonneg _) (le_max_right _ _) _
  linarith only [variation_bound hN ρ, hle]

end DependentRotations
