import EntropySecondOrder.Path
import EntropySecondOrder.SpliceGrowth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrated power inequality at every finite matrix size
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped Topology

open Contraction

namespace Path

variable [FiniteDimensional ℝ E] {P : Frame E} (U : Path P)

theorem mass_nonneg (s : ℝ) : 0 ≤ U.mass s :=
  integral_nonneg fun t => (U.contra t).error_nonneg P s

omit [FiniteDimensional ℝ E] in
theorem mass_zero : U.mass 0 = ∫ t, P.f (U.K t) := by
  simp only [mass,f,A,curve_zero]

theorem mass_deriv (s : ℝ) : HasDerivAt U.mass (2 * U.B s) s := by
  let b := max s 0 + 1
  have hb : s < b := lt_of_le_of_lt (le_max_left s 0) (lt_add_one _)
  have hbp : 0 < b := lt_of_le_of_lt (le_max_right s 0) (lt_add_one _)
  let g := fun u t => 2 * U.Q u t
  have d (t u : ℝ) : HasDerivAt (fun a => U.f a t) (g u t) u :=
    (U.contra t).error_deriv P u
  have hm (t : ℝ) (x : ℝ) (hx : x ∈ Iio b) :
      ‖g x t‖ ≤ 2 * exp (2*b) * P.f (U.K t) := by
    have hq : 0 ≤ U.Q x t := (P.Q_bounds ((U.contra t).curve_contra x)).1
    have hf : 0 ≤ P.f (U.K t) :=
      sub_nonneg.mpr (((U.contra t).upper P.e).trans_eq P.dot)
    have he := ((U.contra t).Q_le_error P x).trans ((U.contra t).error_bound P x)
    have hl : exp (2 * max x 0) ≤ exp (2*b) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le (le_of_lt hx) hbp.le) (by norm_num))
    dsimp only [g]
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hq),mul_assoc]
    exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right hl hf)) (by norm_num)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := U.f) (F' := g) (bound := fun t => 2 * exp (2*b) * P.f (U.K t))
    (Iio_mem_nhds hb)
    (Eventually.of_forall fun x => (U.contF x).aestronglyMeasurable) (U.intF s)
    ((continuous_const.mul (U.contQ s)).aestronglyMeasurable)
    (Eventually.of_forall hm)
    (U.integrable.const_mul (2 * exp (2*b)))
    (Eventually.of_forall fun t x _ => d t x)
  simpa only [g,integral_const_mul,B] using h.2

/-- Equations (26) and (27) with no remaining regularity assumptions on
the parameter-dependent integral. -/
theorem compare (h : U.Averaging) {s C : ℝ} (hs : 0 ≤ s) (hC : 63 ≤ C) :
    exp (2*s) * splice C (exp (∫ t, P.f (U.K t))) ≤ splice C (exp (U.mass s)) := by
  rw [← U.mass_zero]
  exact splice_compare hC U.mass_deriv U.mass_nonneg (U.two_scales h) hs

end Path
end EntropySecondOrder
