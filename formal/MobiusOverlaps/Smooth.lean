import MobiusOverlaps.Euclidean

/-! Differentiability at every point of the closed ball, and
continuity of the exact scale before taking the supremum. -/

noncomputable section
open Set Metric
namespace MobiusOverlaps.Example
open Normal

theorem differentiable_den : Differentiable ℝ den := by
  unfold den sq norm2
  fun_prop

theorem differentiable_rotate (a : Bool) : Differentiable ℝ (rotate a) := by
  cases a <;> unfold rotate turn numerator <;> simp only [Bool.false_eq_true,if_false,if_true]
    <;> fun_prop

theorem differentiable_step (a : Letter) {x : Point} (hx : x ∈ unit) :
    DifferentiableAt ℝ (step a) x := by
  have b (i : Bool) {y : Point} (hy : y ∈ unit) : DifferentiableAt ℝ (body i) y := by
    cases i
    · change DifferentiableAt ℝ (fun x : Point => (1/16 : ℝ) • x) y
      fun_prop
    · have d : DifferentiableAt ℝ special y := by
        have dn : Differentiable ℝ num := by unfold num axis sq norm2; fun_prop
        exact ((differentiable_den y).inv (den_pos hy).ne').smul (dn y)
      change DifferentiableAt ℝ (fun x => (1/16 : ℝ) • special x + axis (1/2)) y
      exact (d.const_smul (1/16 : ℝ)).add_const (axis (1/2))
  exact (b a.1 (spin_unit a.2 hx)).comp x (differentiable_rotate a.2 x)

theorem differentiable_run (w : List Letter) {x : Point} (hx : x ∈ unit) :
    DifferentiableAt ℝ (run w) x := by
  induction w with
  | nil => exact differentiableAt_id
  | cons a w ih =>
    exact (differentiable_step a (run_unit w hx)).comp x ih

theorem differentiable_transform (w : List Letter) {z : Space}
    (hz : z ∈ closedBall (0:Space) 1) : DifferentiableAt ℝ (transform w) z :=
  chart.differentiableAt.comp z
    ((differentiable_run w (read_ball.mpr hz)).comp z chart.symm.differentiableAt)

theorem continuous_scale (w : List Letter) {x : Point} (hx : x ∈ unit) :
    ContinuousAt (scale w) x := by
  induction w with
  | nil => exact continuousAt_const
  | cons a w ih =>
    have c (i : Bool) {y : Point} (hy : y ∈ unit) : ContinuousAt (factor i) y := by
      cases i
      · exact continuousAt_const
      · exact continuousAt_const.div (continuousAt_const.mul
          (differentiable_den y).continuousAt) (mul_ne_zero (by norm_num) (den_pos hy).ne')
    exact ((c a.1 (run_unit w hx)).comp (differentiable_run w hx).continuousAt).mul ih

theorem continuous_dilation (w : List Letter) {z : Space}
    (hz : z ∈ closedBall (0:Space) 1) : ContinuousAt (dilation w) z :=
  (continuous_scale w (read_ball.mpr hz)).comp chart.symm.continuous.continuousAt

end MobiusOverlaps.Example
