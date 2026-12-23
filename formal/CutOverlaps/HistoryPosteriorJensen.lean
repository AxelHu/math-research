import CutOverlaps.HistoryPosteriorMean

/-! A single integrated likelihood inequality handles both directions
of the mutual information estimate and the label code. -/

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

theorem compare (z : G → X → Z) (f r : G → X → X → ℝ)
    (pay : ∀ g x y, joint p q z g x y * exp (f g x y) ≤ r g x y)
    (total : ∑ x, ∑ y, ∑ g, r g x y ≤ 1) :
    mean p q z f ≤ 0 := by
  have local_fee (g : G) (x y : X) :
      joint p q z g x y * f g x y ≤ r g x y - joint p q z g x y := by
    rw [le_sub_iff_add_le]
    simpa only [mul_one,mul_add] using
      (mul_le_mul_of_nonneg_left (add_one_le_exp (f g x y))
        (nonneg hp hq z g x y)).trans (pay g x y)
  have bound := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    sum_le_sum (s := univ) fun g _ => local_fee g x y
  simp only [sum_sub_distrib,mass_one hp one unit] at bound
  exact bound.trans (sub_nonpos.mpr total)

omit one unit [Fintype G] in
theorem on_support (z : G → X → Z) (f r : G → X → X → ℝ)
    (nn : ∀ g x y, 0 ≤ r g x y)
    (pay : ∀ g x y, 0 < joint p q z g x y → joint p q z g x y * exp (f g x y) ≤ r g x y)
    (g : G) (x y : X) :
    joint p q z g x y * exp (f g x y) ≤ r g x y := by
  rcases (nonneg hp hq z g x y).eq_or_lt with eq | lt
  · rw [←eq,zero_mul]
    exact nn _ _ _
  · exact pay g x y lt

end CutOverlaps.History.Posterior
