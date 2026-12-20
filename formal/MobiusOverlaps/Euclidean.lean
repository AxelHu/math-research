import MobiusOverlaps.Scales
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! The algebraic coordinates above carry the product topology.
Here we transport them to the genuine Euclidean metric in four
dimensions. The chart is a continuous linear equivalence. -/

noncomputable section
open Set Metric
namespace MobiusOverlaps.Example
open Normal

abbrev Space := EuclideanSpace ℝ (Fin 4)

def chart : Point ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 ![x.1,x.2.1,x.2.2.1,x.2.2.2]
      invFun := fun y => (y 0,y 1,y 2,y 3)
      left_inv := by intro x; rfl
      right_inv := by intro y; ext i; fin_cases i <;> rfl
      map_add' := by intros; ext i; fin_cases i <;> rfl
      map_smul' := by intros; ext i; fin_cases i <;> rfl }

theorem chart_sq (x : Point) : ‖chart x‖^2 = sq x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change x.1^2 + (x.2.1^2 + (x.2.2.1^2+x.2.2.2^2)) =
    x.1^2 + (x.2.1^2 + x.2.2.1^2 + x.2.2.2^2)
  ring

theorem chart_dist (x y : Point) : dist (chart x) (chart y)^2 = sq (x-y) := by
  rw [dist_eq_norm,←map_sub,chart_sq]

theorem chart_ball {x : Point} : chart x ∈ closedBall (0 : Space) 1 ↔ x ∈ unit := by
  rw [mem_closedBall,dist_zero_right,←sq_le_sq₀ (_root_.norm_nonneg _) zero_le_one,
    chart_sq,one_pow]
  rfl

theorem read_ball {z : Space} : chart.symm z ∈ unit ↔ z ∈ closedBall (0 : Space) 1 := by
  rw [←chart_ball,chart.apply_symm_apply]

def transform (w : List Letter) (z : Space) := chart (run w (chart.symm z))

def dilation (w : List Letter) (z : Space) := scale w (chart.symm z)

theorem euclidean_distance (w : List Letter) {u v : Space}
    (hu : u ∈ closedBall (0:Space) 1) (hv : v ∈ closedBall (0:Space) 1) :
    dist (transform w u) (transform w v)^2 =
      dilation w u * dilation w v * dist u v^2 := by
  rw [transform,transform,chart_dist,run_distance _ (read_ball.mpr hu) (read_ball.mpr hv),
    ←chart_dist,chart.apply_symm_apply,chart.apply_symm_apply]
  rfl

theorem contraction (w : List Letter) {u v : Space}
    (hu : u ∈ closedBall (0:Space) 1) (hv : v ∈ closedBall (0:Space) 1) :
    dist (transform w u) (transform w v) ≤ (1/9 : ℝ)^w.length * dist u v := by
  rw [←sq_le_sq₀ dist_nonneg (mul_nonneg (by positivity) dist_nonneg),
    euclidean_distance w hu hv,mul_pow,pow_two ((1/9 : ℝ)^w.length)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul (scale_bounds w (read_ball.mpr hu)).2 (scale_bounds w (read_ball.mpr hv)).2
    (scale_pos w (read_ball.mpr hv)).le (by positivity)

theorem inside {x : Point} (hx : x ∈ attractor) : chart x ∈ ball (0 : Space) 1 := by
  obtain ⟨a,y,hy,rfl⟩ := backward hx
  rw [mem_ball,dist_zero_right,←sq_lt_sq₀ (_root_.norm_nonneg _) zero_le_one,
    chart_sq,one_pow]
  exact (body_radius a.1 (spin_unit a.2 (in_unit hy))).trans_lt (by norm_num)

end MobiusOverlaps.Example
