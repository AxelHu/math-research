import CutOverlaps.DifferenceNet

/-! A bound for the divided difference controls the size and
the Lipschitz constant of the original function on the image.
The factor b is kept on the left in the variation estimate. -/

noncomputable section
namespace CutOverlaps.Interpolate

variable {X : Type*} {V : X → ℂ} {f : ℂ → ℂ} {D b E F C R M : ℝ}

structure Control (V : X → ℂ) (f : ℂ → ℂ) (b F : ℝ) : Prop where
  amount : 0 ≤ F
  height : ∀ x, ‖f (V x)‖ ≤ F
  variation : ∀ x y, b*dist (f (V x)) (f (V y)) ≤ F*dist (V x) (V y)

theorem Control.mono (h : Control V f b F) (le : F ≤ C) : Control V f b C :=
  ⟨h.amount.trans le,fun x => (h.height x).trans le,fun x y =>
    (h.variation x y).trans (mul_le_mul_of_nonneg_right le dist_nonneg)⟩

theorem Tube.control (h : Tube V f R M) (pos : 0 < R) (pm : 0 < M)
    (short : ∀ x y, dist (V x) (V y) < R) (small : b ≤ 1) :
    Control V f b (max M (2*M/R)) := by
  refine ⟨pm.le.trans (le_max_left _ _),fun x => (h.center pos x).trans (le_max_left _ _),?_⟩
  intro x y
  rw [←Distortion.distance,mul_left_comm,mul_comm _ (dist _ _)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) small).trans
      ((h.slope pos y (Metric.mem_ball.mpr (short x y))).trans (le_max_right _ _)))
    dist_nonneg

theorem variation (f : ℂ → ℂ) (a x y : ℂ) :
    dist (f x) (f y) ≤ dist x y * ‖dslope f a x‖ +
      dist y a * dist (dslope f a x) (dslope f a y) := by
  have split : f x-f y = (x-y)*dslope f a x+(y-a)*(dslope f a x-dslope f a y) := by
    calc
      f x-f y = (f x-f a)-(f y-f a) := by ring
      _ = _ := by rw [←Distortion.secant_mul,←Distortion.secant_mul]; ring
  rw [dist_eq_norm,split,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])

end CutOverlaps.Interpolate
