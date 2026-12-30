module
public import PriceTriangle.Median
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Euclidean normalization

Use one half-turn of directions and scale the threshold coordinate by
one half. This gives the usual isotropic measure on lines normalized so
that the measure of lines separating two points is their distance.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle.Euclidean
open MeasureTheory Real

def directions : Measure ℝ := volume.restrict (Set.Ioc (-(π/2)) (π/2))

def project (z : ℂ) (θ : ℝ) : ℝ := (z.re * cos θ + z.im * sin θ) / 2

theorem continuous_project (z : ℂ) : Continuous (project z) := by
  unfold project
  fun_prop

def vertex (z : ℂ) : Projection directions where
  val := project z
  measurable := (continuous_project z).measurable
  integrable := (continuous_project z).integrableOn_Ioc

theorem integral_cos_abs (a : ℝ) :
    (∫ θ, |cos (θ - a)| ∂directions) = 2 := by
  have hπ : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have hper : Function.Periodic (fun t => |cos t|) π := by
    intro t
    simp [cos_add_pi]
  have h := hper.intervalIntegral_add_eq (-(π/2)-a) (-(π/2))
  rw [show -(π/2)-a+π = π/2-a by ring,show -(π/2)+π = π/2 by ring] at h
  unfold directions
  rw [← intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_comp_sub_right (fun t => |cos t|),h]
  have he : Set.EqOn (fun t => |cos t|) cos (Set.uIcc (-(π/2)) (π/2)) := by
    rw [Set.uIcc_of_le hπ]
    exact fun _ hx => abs_of_nonneg (cos_nonneg_of_mem_Icc hx)
  rw [intervalIntegral.integral_congr he,integral_cos,sin_neg,sin_pi_div_two]
  norm_num

theorem project_abs (z : ℂ) (θ : ℝ) :
    |project z θ| = ‖z‖ / 2 * |cos (θ - z.arg)| := by
  have he : project z θ = ‖z‖ / 2 * cos (θ - z.arg) := by
    rw [project,cos_sub,← Complex.norm_mul_cos_arg z,← Complex.norm_mul_sin_arg z]
    ring
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ ‖z‖ / 2 by positivity)]

theorem length_eq (z w : ℂ) :
    Triangle.length directions (vertex z).val (vertex w).val = dist z w := by
  have hs (θ : ℝ) : (vertex z).val θ - (vertex w).val θ = project (z-w) θ := by
    simp only [vertex,project,Complex.sub_re,Complex.sub_im]
    ring
  unfold Triangle.length
  simp_rw [hs,project_abs]
  rw [integral_const_mul,integral_cos_abs,dist_eq_norm]
  ring

theorem affine_eq (A B C : ℂ) (u v w : ℝ) :
    (vertex A).affine (vertex B) (vertex C) u v w =
      vertex (u • A + v • B + w • C) := by
  have h : site (project A) (project B) (project C) u v w =
      project (u • A + v • B + w • C) := by
    funext θ
    simp only [site,project,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul]
    ring
  unfold Projection.affine vertex
  congr

/-- The classical distance sum above the half perimeter. -/
def excessAt (A B C Z : ℂ) : ℝ :=
  dist Z A + dist Z B + dist Z C - (dist A B + dist B C + dist C A)/2

theorem distance_gap (A B C : ℂ) (u v w : ℝ) :
    (vertex A).distanceGap (vertex B) (vertex C) u v w =
      excessAt A B C (u • A + v • B + w • C) := by
  rw [Projection.distanceGap,affine_eq]
  simp only [gap,length_eq,excessAt]

end PhasePrices.Triangle.Euclidean
