import TwoLines.RadixErgodic

/-!
# The Lyapunov exponent in the real chart

The derivative is evaluated at the tail. Both the logarithm and
the average are taken with respect to the original coding law.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology

variable (N : ℕ) [NeZero N]

def chartPoint (x : ℝ) := H (code N x)

theorem chartPoint_bound (x : ℝ) : ‖chartPoint N x‖ ≤ 8 :=
  (H_norm_box (code_mem N x)).le

theorem chartPoint_eq (x : ℝ) :
    chartPoint N x = T (digit N x) (chartPoint N (shift N x)) := by
  unfold chartPoint
  rw [code_eq N x, H_f _ (code_mem N _)]

def branchScale (x : ℝ) : ℝ :=
  ‖dT (digit N x) (chartPoint N (shift N x))‖

theorem branchScale_upper (x : ℝ) : branchScale N x ≤ 4 * eps N :=
  dT_norm_le _ (chartPoint_bound N _)

theorem branchScale_lower (x : ℝ) : (4/9) * eps N ≤ branchScale N x := by
  let i := digit N x
  let w := chartPoint N (shift N x)
  have hw : ‖w‖ ≤ 8 := chartPoint_bound N _
  have hp := denom_norm_pos i hw
  have hb : ‖denom i w‖ ^ 2 ≤ (3/2:ℝ)^2 := by
    exact pow_le_pow_left₀ hp.le (denom_upper i hw) _
  change _ ≤ ‖dT i w‖
  rw [dT, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (eps_pos N),
    le_div_iff₀ (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_left hb (eps_pos N).le]

theorem branchScale_pos (x : ℝ) : 0 < branchScale N x :=
  (mul_pos (by norm_num) (eps_pos N)).trans_le (branchScale_lower N x)

theorem branchScale_measurable : Measurable (branchScale N) := by
  have hc : Measurable (fun x => (coeff (digit N x) : ℂ)) :=
    (measurable_of_countable (fun i : Letter N => (coeff i : ℂ))).comp (digit_measurable N)
  have hw : Measurable (fun x => chartPoint N (shift N x)) :=
    H_continuous.measurable.comp ((code_measurable N).comp (shift_measurable N))
  exact (measurable_const.div ((measurable_const.sub (hc.mul hw)).pow_const 2)).norm

def logCost (x : ℝ) := -Real.log (branchScale N x)

theorem logCost_measurable : Measurable (logCost N) :=
  (branchScale_measurable N).log.neg

theorem logCost_lower (x : ℝ) : -Real.log (4 * eps N) ≤ logCost N x :=
  neg_le_neg (Real.log_le_log (branchScale_pos N x) (branchScale_upper N x))

theorem logCost_lower_pos : 0 < -Real.log (4 * eps N) := by
  exact neg_pos.mpr (Real.log_neg (mul_pos (by norm_num) (eps_pos N)) (by linarith [eps_le N]))

theorem logCost_pos (x : ℝ) : 0 < logCost N x :=
  (logCost_lower_pos N).trans_le (logCost_lower N x)

theorem logCost_integrable : Integrable (logCost N) lengthLaw := by
  apply Integrable.of_bound (logCost_measurable N).aestronglyMeasurable
    (-Real.log ((4/9) * eps N))
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_pos (logCost_pos N x)]
  exact neg_le_neg (Real.log_le_log (mul_pos (by norm_num) (eps_pos N))
    (branchScale_lower N x))

def lyapunov := ∫ x, logCost N x ∂lengthLaw

theorem lyapunov_pos : 0 < lyapunov N := by
  have h := integral_mono (μ := lengthLaw) (integrable_const _)
    (logCost_integrable N) (show (fun _ => -Real.log (4 * eps N)) ≤ logCost N from
      logCost_lower N)
  exact (logCost_lower_pos N).trans_le (by simpa [lyapunov] using h)

def costSum (n : ℕ) (x : ℝ) := birkhoffSum (shift N) (logCost N) n x

theorem costSum_zero (x : ℝ) : costSum N 0 x = 0 := birkhoffSum_zero _ _ _

theorem costSum_succ (n : ℕ) (x : ℝ) :
    costSum N (n+1) x = logCost N x + costSum N n (shift N x) :=
  birkhoffSum_succ' _ _ _ _

theorem costSum_nonneg (n : ℕ) (x : ℝ) : 0 ≤ costSum N n x := by
  unfold costSum birkhoffSum
  exact Finset.sum_nonneg fun k _ => (logCost_pos N ((shift N)^[k] x)).le

theorem costScale_succ (n : ℕ) (x : ℝ) :
    Real.exp (-costSum N (n+1) x) =
    branchScale N x * Real.exp (-costSum N n (shift N x)) := by
  rw [costSum_succ, neg_add, Real.exp_add, logCost, neg_neg, Real.exp_log (branchScale_pos N x)]

theorem ae_cost_average :
    ∀ᵐ x ∂lengthLaw, Tendsto (fun n : ℕ => costSum N n x / n) atTop (𝓝 (lyapunov N)) :=
  ErgodicAverage.ae_average_tendsto (shift_ergodic N)
    (logCost_measurable N) (logCost_integrable N)

def dimensionRate := Real.log (radix N) / lyapunov N

theorem dimensionRate_pos : 0 < dimensionRate N :=
  div_pos (Real.log_pos (one_lt_radix N)) (lyapunov_pos N)

end
end TwoLines
