import CircleLists.Ordered.RowDerivative

/-! The squared norm of each actual row and its shifted-weight integrability. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ) (A : H →L[ℂ] Lp E 2 ν)

theorem sq_integral (b : Lp E 2 ν) : ‖b‖^2 = ∫ u, ‖b u‖^2 ∂ν := by
  rw [←Hilbert.re_diag,L2.inner_def]
  apply (integral_re (L2.integrable_inner (𝕜:=ℂ) b b)).symm.trans
  exact integral_congr_ae (ae_of_all _ fun u => Hilbert.re_diag (b u))

omit [InnerProductSpace ℂ E] in
theorem sq_mem (b : Lp E 2 ν) : Integrable (fun u => ‖b u‖^2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp (Lp.memLp b)

theorem row_norm (a t : ℝ) (x : H) :
    ‖row ν A a t x‖^2 = ∫ u, Hilbert.lorentz (a*t-u) * ‖A x u‖^2 ∂ν := by
  rw [sq_integral]
  apply integral_congr_ae
  filter_upwards [mul_rep ν (window a t) (A x)] with u hu
  change ‖mulOp ν (window a t) (A x) u‖^2 = _
  rw [hu,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact congrArg (· * ‖A x u‖^2) (weight_sq _)

theorem lorentz_integrable {f : ℝ → ℝ} (hf : Integrable f ν) (r : ℝ) :
    Integrable (fun u => Hilbert.lorentz (r-u) * f u) ν := by
  have hm : Measurable (fun u => Hilbert.lorentz (r-u)) := by
    unfold Hilbert.lorentz
    fun_prop
  refine hf.bdd_mul hm.aestronglyMeasurable (c:=1) (ae_of_all _ (fun u => ?_))
  rw [←weight_sq,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (weight_nn _) (weight_le _)

theorem row_shift {a : ℝ} (ha : |a| ≤ 1) (t h : ℝ) (x : H) :
    ‖row ν A a (t-h) x‖^2 ≤ Hilbert.shiftFactor h * ‖row ν A a t x‖^2 := by
  rw [row_norm,row_norm,←integral_const_mul]
  have he := lorentz_integrable ν (sq_mem ν (A x))
  apply integral_mono (he _) ((he _).const_mul _)
  intro u
  dsimp only
  rw [←mul_assoc,show a*(t-h)-u = a*t-u-a*h by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Hilbert.shifted_weight _ _ _ (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha)

end Radial

end CircleLists.Ordered
