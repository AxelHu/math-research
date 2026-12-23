import CutOverlaps.HistoryPosteriorTable

/-! Marginals and log likelihood under the posterior coupling. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

theorem mean_sub (p : X → ℝ) (q : G → ℝ) (z : G → X → Z)
    (f g : G → X → X → ℝ) :
    mean p q z (fun i x y => f i x y - g i x y) = mean p q z f - mean p q z g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_mul (p : X → ℝ) (q : G → ℝ) (z : G → X → Z)
    (s : ℝ) (f : G → X → X → ℝ) :
    mean p q z (fun i x y => s * f i x y) = s * mean p q z f := by
  simp only [mean,mul_sum,mul_left_comm s]

variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

include hp

theorem marginal (q : G → ℝ) (z : G → X → Z) (f : G → X → ℝ) :
    mean p q z (fun i x _ => f i x) = ∑ i, q i * ∑ x, p x * f i x := by
  unfold mean
  conv_rhs => simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  simp only [joint,←sum_mul,←mul_sum,draws hp,mul_assoc]

include one unit

theorem mass_one (z : G → X → Z) : ∑ x, ∑ y, ∑ g, joint p q z g x y = 1 := by
  simpa only [mean,mul_one,one,unit] using marginal hp q z (fun _ _ => 1)

theorem constant (z : G → X → Z) (b : ℝ) :
    mean p q z (fun _ _ _ => b) = b := by
  rw [mean]
  simp only [←sum_mul,mass_one hp one unit,one_mul]

end CutOverlaps.History.Posterior
