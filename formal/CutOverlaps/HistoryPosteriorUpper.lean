import CutOverlaps.HistoryPosteriorJensen
import CutOverlaps.HistoryPosteriorLogs

/-! Remove the mutual information between the two conditional draws
before paying for the report. The comparison measure replaces the
pair marginal by independent resampling inside its coarse cell. -/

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

theorem upper (c : X → C) (z : G → X → Z) :
    information p q (withCoarse c z) ≤ reported p q c z := by
  let t := withCoarse c z
  let f := fun g x y => score p q t g x y -
    (log (mass p c x) - log (mass p (t g) x))
  let r := fun g x y => joint p q t g x y / pair p q t x y * draw p c x y
  have pos (x y : X) : 0 ≤ pair p q t x y :=
    sum_nonneg fun g _ => nonneg hp hq t g x y
  have nn (g : G) (x y : X) : 0 ≤ r g x y :=
    mul_nonneg (div_nonneg (nonneg hp hq t g x y) (pos x y)) (draw_nonneg hp c x y)
  have pay (g : G) (x y : X) (h : 0 < joint p q t g x y) :
      joint p q t g x y * exp (f g x y) ≤ r g x y := by
    obtain ⟨same,a,b⟩ := supported hp hq h
    have coarse : c y = c x := congrArg Prod.fst same
    have m := mass_pos hp (t g) x
    have d := mass_pos hp c x
    unfold f r score
    rw [exp_sub,exp_sub,exp_sub,exp_sub,exp_log h,exp_log a,exp_log b,exp_log m,exp_log d]
    unfold joint draw
    rw [if_pos same,if_pos coarse]
    exact le_of_eq (by field_simp)
  have total : ∑ x, ∑ y, ∑ g, r g x y ≤ 1 := by
    have prior : ∑ x, ∑ y, draw p c x y = 1 := by simp only [draws hp,one]
    rw [←prior]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold r
    rw [←sum_mul,←sum_div]
    exact mul_le_of_le_one_left (draw_nonneg hp c x y) (div_self_le_one _)
  have le := compare hp hq one unit t f r (on_support hp hq t f r nn pay) total
  unfold f t at le
  rw [mean_sub,sub_nonpos,log_report hp] at le
  exact (div_le_iff₀ log_two).mpr le

end CutOverlaps.History.Posterior
