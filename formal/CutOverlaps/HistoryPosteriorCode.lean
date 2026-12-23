import CutOverlaps.HistoryPosteriorJensen
import CutOverlaps.HistoryPosteriorLogs

/-! A conditional code relative to the second posterior draw. Its
normalization uses the column sum of the code kernel, independent
of the number and relative masses of spellings per label. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

variable [Fintype V] {B : ℝ} {K : V → V → ℝ}

variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

def bill (p : X → ℝ) (q : G → ℝ) (v : X → V) (K : V → V → ℝ)
    (B : ℝ) (g : G) (x y : X) :=
  q g * (p x / mass p v x * K (v x) (v y)) * p y / B

include hp one unit

theorem normalized (v : X → V) (nn : ∀ i j, 0 ≤ K i j)
    (bound : ∀ j, ∑ i, K i j ≤ B) (pos : 0 < B) :
    ∑ x, ∑ y, ∑ g, bill p q v K B g x y ≤ 1 := by
  unfold bill
  rw [sum_comm]
  simp only [←sum_div,←sum_mul,unit,one_mul]
  refine (div_le_iff₀ pos).mpr ?_
  rw [one_mul,←mul_one B,←one,mul_sum]
  refine sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_right
    ((fiber_cancel hp v (f := fun i => K i (v y)) (fun i => nn i _)).trans
      (bound _)) (hp y).le

include hq

theorem code (z : G → X → Z) (v : X → V) (cost : X → X → ℝ)
    (pay : ∀ g x y, z g y = z g x → tolerance (cost x y) ≤ K (v x) (v y))
    (nn : ∀ i j, 0 ≤ K i j) (bound : ∀ j, ∑ i, K i j ≤ B) (pos : 0 < B) :
    mean p q z (fun g x y => log (mass p (z g) x) - log (mass p v x) -
      log 2 * cost x y - log B) ≤ 0 := by
  apply compare hp hq one unit _ _ _ _ (normalized hp one unit v nn bound pos)
  apply on_support hp hq
  · intro g x y
    exact div_nonneg (mul_nonneg (mul_nonneg (hq g)
      (mul_nonneg (div_nonneg (hp x).le (mass_pos hp v x).le) (nn _ _))) (hp y).le) pos.le
  intro g x y h
  have hit := (supported hp hq h).1
  have m := mass_pos hp (z g) x
  have l := mass_pos hp v x
  unfold bill
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pay g x y hit) (div_nonneg (hp x).le l.le))
      (hq g)) (hp y).le) pos.le)
  unfold joint draw
  rw [if_pos hit,exp_sub,exp_sub,exp_sub,exp_log m,exp_log l,exp_log pos,
    tolerance,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_neg,exp_neg]
  exact le_of_eq (by field_simp)

end CutOverlaps.History.Posterior
