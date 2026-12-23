import CutOverlaps.HistoryPosteriorMean

/-! Log likelihoods of the report, coarse cell and fine cell expressed
in the same posterior law. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

theorem log_two : 0 < log 2 := log_pos (by norm_num)

variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

include hp

theorem log_mass (q : G → ℝ) (z : G → X → Z) (f : G → X → V) :
    mean p q z (fun g x _ => log (mass p (f g) x)) =
      -(given p q f * log 2) := by
  rw [marginal hp,given,sum_mul,←sum_neg_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_assoc,entropy,div_mul_cancel₀ _ log_two.ne',mul_neg,neg_neg]

theorem log_report (q : G → ℝ) (c : X → C) (z : G → X → Z) :
    mean p q (withCoarse c z) (fun g x _ => log (mass p c x) -
      log (mass p (withCoarse c z g) x)) = reported p q c z * log 2 := by
  rw [mean_sub,log_mass hp,log_mass hp]
  unfold withCoarse
  simp only [reported,conditional,given,mul_sub,sum_sub_distrib,←sum_mul]
  ring

include unit

theorem log_labels (c : X → C) (z : G → X → Z) (v : X → V) :
    mean p q (withCoarse c z) (fun g x _ => log (mass p (withCoarse c z g) x) -
      log (mass p (fun t => (c t,v t)) x)) =
        (conditional p c v - reported p q c z) * log 2 := by
  rw [mean_sub,log_mass hp,log_mass hp]
  unfold withCoarse
  simp only [reported,conditional,given,mul_sub,sum_sub_distrib,←sum_mul,unit,one_mul]
  ring

end CutOverlaps.History.Posterior
