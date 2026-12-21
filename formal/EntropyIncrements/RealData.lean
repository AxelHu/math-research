import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Scalar input for the shifted entropy power inequality

Here t is log signal amplitude, F the mutual information in nats,
and M the mean square standardized score. No joint realization across
different partial sums is required. The two noise terms need neither
continuity nor individual bounds.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

/-- Data for a single observation channel. -/
structure Profile (H : ℝ) where
  F : ℝ → ℝ
  M : ℝ → ℝ
  derivative : ∀ t, HasDerivAt F (1 - M t) t
  continuous : Continuous M
  start : Tendsto F atBot (𝓝 0)
  finish : Tendsto F atTop (𝓝 H)
  left : Tendsto M atBot (𝓝 1)
  right : Tendsto M atTop (𝓝 1)
  unit : ∀ t, M t ∈ Set.Ioc (0 : ℝ) 1

/-- Scores of the total and of its convolution factors. In the test,
q is the square of the correlation of the two Gaussian noises. -/
structure RealData {J : Type*} [Fintype J] (w : J → ℝ) (H : ℝ) (L : J → ℝ) where
  full : Profile H
  part : ∀ j, Profile (L j)
  weight : ∀ j, 0 ≤ w j
  projection : ∀ t j, full.M t ≤ (part j).M t
  η : ℝ → ℝ
  Q : J → ℝ → ℝ
  eta_nonneg : ∀ t, 0 ≤ η t
  Q_nonneg : ∀ j t, 0 ≤ Q j t
  budget : ∀ t, (∑ j, w j * Q j t) ≤ full.M t * (1 - full.M t) - η t
  test : ∀ (t : ℝ) (j : J) (q : ℝ), q ∈ Set.Ioc (0 : ℝ) 1 →
    q * (full.M t)^2 * (1 - (part j).M (t - log q / 2)) ≤
      (part j).M (t - log q / 2) * (Q j t + q^2 * η t)

/-- Shift before squaring. -/
def shifted (H : ℝ) : ℝ := (exp H - 1)^2

end EntropyIncrements
