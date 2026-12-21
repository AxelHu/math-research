import EntropyIncrements.Heat.Smooth
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform Lipschitz bounds for the Fisher curve and its derivative

After projecting the first derivative only the first two posterior
moments remain. Their time derivatives involve at most the fourth moment.
The common integral bound therefore applies once more, uniformly over
all finite restrictions and their normalized weights.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal

namespace EntropyIncrements.Gauss

open Moving

variable {Ω : Type*} [Fintype Ω]
variable (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
include hw hw1

theorem fisher_deriv_hasDerivAt (t : ℝ) :
    HasDerivAt (deriv (fisher w Y))
      (∑ i, w i * ∫ g, acceleration w Y i t g ∂std) t := by
  rw [show deriv (fisher w Y) = _ from funext fun r =>
    (fisher_derivative_projected w Y hw hw1 r).deriv]
  exact mean_derivative w Y hw hw1 (projected w Y) (acceleration w Y)
    (projected_continuous w Y hw hw1) (projected_integrable w Y hw hw1)
    (acceleration_continuous w Y hw hw1) (acceleration_bound w Y hw hw1)
    (projected_derivative w Y hw hw1) t

theorem fisher_second_deriv_bound (t : ℝ) :
    |deriv (deriv (fisher w Y)) t| ≤ (fisherCurvatureBound : ℝ) := by
  rw [(fisher_deriv_hasDerivAt w Y hw hw1 t).deriv]
  exact mean_bound w Y hw hw1 (fun i => acceleration w Y i t) t
    (fun i => acceleration_continuous w Y hw hw1 i t)
    (fun i => acceleration_bound w Y hw hw1 i t)

theorem fisher_lipschitz : LipschitzWith fisherCurvatureBound (fisher w Y) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fisher_contDiff w Y hw hw1).differentiable_one ?_
  intro t
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  exact fisher_deriv_bound w Y hw hw1 t

theorem fisher_deriv_lipschitz :
    LipschitzWith fisherCurvatureBound (deriv (fisher w Y)) := by
  refine lipschitzWith_of_nnnorm_deriv_le
    (fun t => (fisher_deriv_hasDerivAt w Y hw hw1 t).differentiableAt) ?_
  intro t
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  exact fisher_second_deriv_bound w Y hw hw1 t

end EntropyIncrements.Gauss
