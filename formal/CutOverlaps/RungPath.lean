import CutOverlaps.RungStep

/-! If the two paths start together and terminate
at the two actual values, a distance at scale t is paid
once by all subsequent jumps of either path. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer

variable {E : Type*} [PseudoMetricSpace E] (a b : ℕ → E) {t T : ℕ}

theorem pair_distance (h : t ≤ T) (same : a t = b t) :
    ((2:ℝ)^t*dist (a T) (b T))^2 ≤ 4*(energy a t T + energy b t T) := by
  have tr := dist_triangle_left (a T) (b T) (a t)
  have e : dist (a t) (b T) = dist (b t) (b T) := by rw [same]
  rw [e] at tr
  have d := mul_le_mul_of_nonneg_left tr (by positivity : 0 ≤ (2:ℝ)^t)
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) dist_nonneg) d 2).trans ?_
  have pay (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith only [sq_nonneg (x-y)]
  rw [mul_add]
  refine (pay _ _).trans ?_
  have u := path a h
  have v := path b h
  unfold error at u v
  linarith only [u,v]

theorem settle (h : t ≤ T) (same : a t = b t)
    (large : 1/8 < (2:ℝ)^t*dist (a T) (b T)) (s : ℕ) :
    (2:ℝ)^s*dist (a T) (b T) ≤
      32*ratio s t*(energy a t T + energy b t T) := by
  have h1 := pair_distance a b h same
  have h2 : (2:ℝ)^t*dist (a T) (b T) ≤ 32*(energy a t T + energy b t T) := by
    nlinarith only [h1,mul_le_mul_of_nonneg_right large.le
      (by positivity : 0 ≤ (2:ℝ)^t*dist (a T) (b T))]
  have h3 := mul_le_mul_of_nonneg_left h2 (positive s t).le
  rw [←mul_assoc,ratio,div_mul_cancel₀ _ (by positivity)] at h3
  exact h3.trans_eq (by unfold ratio; ring)

end CutOverlaps.Dictionary.Transfer
