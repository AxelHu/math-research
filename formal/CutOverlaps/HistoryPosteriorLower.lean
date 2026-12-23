import CutOverlaps.HistoryPosteriorJensen
import CutOverlaps.HistoryPosteriorLogs

/-! The posterior of the guard is supported on a collision event.
The reference table is the prior of the guard restricted to that event
and divided by the prescribed collision bound. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}


variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

include hp hq one unit

theorem lower {cost : X → X → ℝ}
    (bound : ∀ x y, collision q z x y ≤ tolerance (cost x y)) :
    mean p q z (fun _ x y => cost x y) ≤ information p q z := by
  let f := fun g x y => log 2 * cost x y - score p q z g x y
  let r := fun g x y => pair p q z x y / tolerance (cost x y) *
    (q g * (if z g y = z g x then 1 else 0))
  have pos (x y : X) : 0 ≤ pair p q z x y :=
    sum_nonneg fun g _ => nonneg hp hq z g x y
  have nn (g : G) (x y : X) : 0 ≤ r g x y :=
    mul_nonneg (div_nonneg (pos x y) (tolerance_pos _).le)
      (mul_nonneg (hq g) (ite_nonneg zero_le_one le_rfl))
  have pay (g : G) (x y : X) (h : 0 < joint p q z g x y) :
      joint p q z g x y * exp (f g x y) ≤ r g x y := by
    obtain ⟨same,a,b⟩ := supported hp hq h
    unfold f r score
    rw [if_pos same,mul_one,exp_sub,exp_sub,exp_sub,exp_log h,exp_log a,exp_log b,
      tolerance,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_neg,exp_neg]
    exact le_of_eq (by field_simp)
  have total : ∑ x, ∑ y, ∑ g, r g x y ≤ 1 := by
    rw [←mass_one hp one unit z]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    change _ ≤ pair p q z x y
    unfold r
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (bound x y)
      (div_nonneg (pos x y) (tolerance_pos _).le)).trans_eq
        (div_mul_cancel₀ _ (tolerance_pos _).ne')
  have le := compare hp hq one unit z f r (on_support hp hq z f r nn pay) total
  unfold f at le
  rw [mean_sub,mean_mul,sub_nonpos] at le
  exact (le_div_iff₀' log_two).mpr le

end CutOverlaps.History.Posterior
