import ReturnEntropy.Atoms
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exponential approximation windows for integer frequencies of arbitrary growth. -/
noncomputable section
namespace ReturnEntropy

open MeasureTheory Filter Real
open scoped Topology

def depth (u : ℕ → ℝ) (j : ℕ) := 3 * (u (j+1) + 1)
def radius (u : ℕ → ℝ) (j : ℕ) := exp (-depth u j)

theorem radius_limit {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (radius u) atTop (𝓝 0) := by
  have grow : Tendsto (depth u) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have h : Tendsto (fun j : ℕ => u (j+1)) atTop atTop :=
      hu.comp (tendsto_add_atTop_nat 1)
    filter_upwards [h.eventually (eventually_ge_atTop (max b 0))] with j hj
    change b ≤ 3 * (u (j+1) + 1)
    change max b 0 ≤ u (j+1) at hj
    linarith [le_max_left b (0 : ℝ), le_max_right b (0 : ℝ)]
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)

theorem radius_small {u : ℕ → ℝ} {l j : ℕ} (nonneg : 0 ≤ u (j+1))
    (bound : (l : ℝ) ≤ exp (u (j+1))) : (l : ℝ) * radius u j ≤ 1 / 2 := by
  have h : 0 ≤ radius u j := (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right bound h).trans ?_
  unfold radius depth
  rw [← exp_add]
  have hle : u (j+1) + -(3 * (u (j+1) + 1)) ≤ -1 := by linarith
  refine (exp_le_exp.mpr hle).trans ?_
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])

theorem grid_spacing {u : ℕ → ℝ} {k : ℕ → ℕ}
    (hu : Monotone u) (positive : ∀ j, 1 ≤ u j)
    (size : ∀ j, k j ≤ exp (u j)) (j : ℕ) :
    k (j+1) * radius u j + k j * radius u (j+1) ≤ 1 := by
  have a := radius_small (u := u) (j := j) (by linarith [positive (j+1)]) (size (j+1))
  have b := radius_small (u := u) (l := k j) (j := j+1)
    (by linarith [positive (j+1+1)])
    ((size j).trans (exp_le_exp.mpr (hu (by omega))))
  linarith

variable [MeasurableSpace UnitAddCircle]

/-- Apply the concentration estimate with depths determined by the next frequency.
The tail bound is supplied separately from the arithmetic argument. -/
theorem weighted_return {μ : Measure UnitAddCircle} [IsFiniteMeasure μ]
    {k : ℕ → ℕ} {u loss : ℕ → ℝ} {σ C : ℝ}
    (hk : ∀ j, 0 < k j) (hu : Monotone u) (positive : ∀ j, 1 ≤ u j)
    (grow : Tendsto u atTop atTop) (size : ∀ j, k j ≤ exp (u j))
    (tails : ∀ j (n : ℝ), 1 ≤ n →
      μ.real {x | exp (-n) ≤ ‖k j • x‖} ≤ C * n ^ σ * loss j)
    (cost : Summable (fun j => (u (j+1) + 1) ^ σ * loss j)) :
    ∀ᵐ x ∂μ, x ∈ rationalPoints := by
  refine rational_of_bounds hk (radius_limit grow) (grid_spacing hu positive size)
    ?_ (cost.mul_left (C * (3 : ℝ)^σ))
  intro j
  have h : 0 ≤ u (j+1) + 1 := by linarith [positive (j+1)]
  have large : 1 ≤ depth u j := by
    unfold depth
    linarith [positive (j+1)]
  refine (tails j (depth u j) large).trans ?_
  unfold depth
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) h]
  exact le_of_eq (by ring)

end ReturnEntropy
