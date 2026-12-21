import CutOverlaps.CircleRadii
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! A circle centered at the midpoint between the old
center and a target point can be chosen to cross the
small disk while enclosing the target. -/

noncomputable section
open Metric AffineMap
namespace CutOverlaps.Barrier

variable {a c y : ℂ} {r R : ℝ} {n : ℕ}

theorem contact (pos : 0 < r) (sep : 0 < dist a c)
    (low : dist a c < R) (high : R ≤ dist a c+r/2) :
    ∃ x ∈ sphere a R, x ∈ ball c r := by
  let u := R / dist a c
  have big : 1 ≤ u := (one_le_div sep).mpr low.le
  have mul : u * dist a c = R := div_mul_cancel₀ _ sep.ne'
  refine ⟨lineMap a c u,mem_sphere.mpr ?_,mem_ball.mpr ?_⟩
  · rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le big),mul]
  rw [dist_lineMap_right,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr big)]
  linarith only [mul,pos,high]

theorem contour (s : Finset ℂ) (few : s.card ≤ n*n)
    (pos : 0 < r) (inside : y ∈ ball c (2*r)) (ne : c ≠ y) :
    ∃ (a : ℂ) (R : ℝ), 0 < R ∧ R ≤ 3*r/2 ∧ y ∈ ball a R ∧
      closedBall a R ⊆ ball c (3*r) ∧ (∃ x ∈ sphere a R, x ∈ ball c r) ∧
      ∀ z ∈ sphere a R, ∀ w ∈ s, r/(margin n : ℝ) ≤ dist z w := by
  let a := midpoint ℝ c y
  have size : dist a c = dist c y / 2 := by
    rw [show a = midpoint ℝ c y from rfl,dist_midpoint_left]
    norm_num
    ring
  have equal : dist y a = dist a c := by
    rw [dist_comm y,show a = midpoint ℝ c y from rfl,dist_midpoint_right,dist_midpoint_left]
  have sep : 0 < dist a c := by rw [size]; exact half_pos (dist_pos.mpr ne)
  have short : dist a c < r := by
    rw [size,dist_comm c y]
    linarith only [mem_ball.mp inside]
  obtain ⟨R,low,high,clearance⟩ := avoid s few pos a (dist a c)
  refine ⟨a,R,sep.trans low,by linarith only [short,high],mem_ball.mpr (equal.trans_lt low),
    ?_,contact pos sep low high,clearance⟩
  intro x hx
  apply mem_ball.mpr
  exact (dist_triangle x a c).trans_lt (by linarith only [mem_closedBall.mp hx,short,high,pos])

end CutOverlaps.Barrier
