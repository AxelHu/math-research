import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Exact estimates for the stereographic chart used in the sharp
example for exceptional pins. -/
noncomputable section
namespace ProductFibres.PinSphere

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def chart (e u : E) : E :=
  (1+‖u‖^2)⁻¹ • ((2:ℝ) • u+(1-‖u‖^2) • e)

/-- The chart maps the hyperplane perpendicular to its axis to the
unit sphere. -/
theorem chart_inner (e u v : E) (he : ‖e‖=1)
    (hu : (inner ℝ (u) (e)) = 0) (hv : (inner ℝ (v) (e)) = 0) :
    (inner ℝ (chart e u) (chart e v)) =
      (4*(inner ℝ (u) (v)) + (1-‖u‖^2)*(1-‖v‖^2)) / ((1+‖u‖^2)*(1+‖v‖^2)) := by
  have hv' : (inner ℝ (e) (v)) = 0 := (real_inner_comm v e).trans hv
  have he' : (inner ℝ (e) (e)) = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  simp only [chart,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    hu,hv',he',mul_zero,zero_add,add_zero,mul_one]
  rw [div_eq_mul_inv,mul_inv]
  ring

theorem chart_unit (e u : E) (he : ‖e‖=1) (hu : (inner ℝ (u) (e)) = 0) :
    ‖chart e u‖=1 := by
  have ht := chart_inner e u u he hu hu
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at ht
  have hd : 0 < 1+‖u‖^2 := by positivity
  have hs : (4*‖u‖^2+(1-‖u‖^2)*(1-‖u‖^2))/((1+‖u‖^2)*(1+‖u‖^2))=1 := by
    field_simp [hd.ne']
    ring
  rw [hs] at ht
  nlinarith only [ht,norm_nonneg (chart e u)]

/-- This chord-length identity gives the actual distortion constants
of the chart on every bounded region of the source plane. -/
theorem chart_dist_sq (e u v : E) (he : ‖e‖=1)
    (hu : (inner ℝ (u) (e)) = 0) (hv : (inner ℝ (v) (e)) = 0) :
    dist (chart e u) (chart e v)^2 = 4*dist u v^2/((1+‖u‖^2)*(1+‖v‖^2)) := by
  have hd : 0 < 1+‖u‖^2 := by positivity
  have hd' : 0 < 1+‖v‖^2 := by positivity
  simp only [dist_eq_norm,norm_sub_sq_real,chart_unit e u he hu,chart_unit e v he hv,
    one_pow,chart_inner e u v he hu hv]
  field_simp [hd.ne',hd'.ne']
  ring

/-- On radius-R subsets of the source hyperplane the distortion is
bounded by 2 above and by 2/(1+R²) below. -/
theorem chart_dist_bounds (e u v : E) (R : ℝ) (hR : 0 ≤ R) (he : ‖e‖=1)
    (hu : (inner ℝ (u) (e)) = 0) (hv : (inner ℝ (v) (e)) = 0) (hU : ‖u‖ ≤ R) (hV : ‖v‖ ≤ R) :
    (2/(1+R^2))*dist u v ≤ dist (chart e u) (chart e v) ∧
      dist (chart e u) (chart e v) ≤ 2*dist u v := by
  let D := (1+‖u‖^2)*(1+‖v‖^2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hU' : 1+‖u‖^2 ≤ 1+R^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hU) (add_nonneg hR (norm_nonneg u))]
  have hV' : 1+‖v‖^2 ≤ 1+R^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hV) (add_nonneg hR (norm_nonneg v))]
  have hDD : D ≤ (1+R^2)^2 := by
    simpa only [D,pow_two] using
      (mul_le_mul hU' hV' (by positivity : 0 ≤ 1+‖v‖^2) (by positivity : 0 ≤ 1+R^2))
  have hOne : 1 ≤ D := by
    dsimp [D]
    exact one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg (‖u‖ : ℝ)]) (by linarith [sq_nonneg (‖v‖ : ℝ)])
  have hEq := chart_dist_sq e u v he hu hv
  change dist (chart e u) (chart e v)^2 = 4*dist u v^2/D at hEq
  have up := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*dist u v^2) zero_lt_one hOne
  have hL' := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*dist u v^2) hD hDD
  have lo : ((2/(1+R^2))*dist u v)^2 ≤ dist (chart e u) (chart e v)^2 := by
    rw [hEq,show ((2/(1+R^2))*dist u v)^2 = 4*dist u v^2/(1+R^2)^2 by rw [mul_pow,div_pow]; ring]
    exact hL'
  have hi : (dist (chart e u) (chart e v))^2 ≤ (2*dist u v)^2 := by
    rw [hEq]
    simpa only [div_one, mul_pow, show (2:ℝ)^2=4 by norm_num] using up
  exact ⟨le_of_sq_le_sq lo dist_nonneg,le_of_sq_le_sq hi (by positivity)⟩

end ProductFibres.PinSphere
