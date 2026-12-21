import CircleLists.Ordered.Triple

/-! Identify the actual integral quadratic form with the squared norm of the adjoint. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
variable {ρ : Measure Z} {ν : Measure W} {u : Z → W → ℂ} {g : W → ℝ} {x : Z → ℂ}

def gramRows (ν : Measure W) (u : Z → W → ℂ) :=
  Matrix.of (fun z y => ∫ w, u z w * conj (u y w) ∂ν)

omit [MeasurableSpace Z] in
theorem tested_one (ν : Measure W) (u : Z → W → ℂ) (x : Z → ℂ) (p : Z × Z) :
    formEntry (gramRows ν u) x p = (∫ w, tested u x p w ∂ν).re := by
  rw [formEntry,gramRows,Matrix.of_apply,Complex.star_def]
  simp only [tested]
  erw [integral_const_mul]
  rw [mul_comm _ (x p.2),←mul_assoc]
  rfl

variable [SFinite ρ] [SFinite ν]

theorem gramRows_energy (hu : Majorized ν u g) (hx : Integrable x ρ) :
    energy ρ (gramRows ν u) x = ∫ w, ‖adjoint ρ u x w‖^2 ∂ν := by
  have h := tested_int hu hx
  rw [energy]
  simp_rw [tested_one]
  erw [integral_re h.integral_prod_left,integral_integral_swap h,
    ←integral_re h.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change (∫ p, tested u x p w ∂(ρ.prod ρ)).re = _
  rw [tested_product,Complex.ofReal_re]

theorem adjoint_lp (hu : Majorized ν u g) (hx : Integrable x ρ) :
    MemLp (adjoint ρ u x) 2 ν := by
  have hm : AEStronglyMeasurable (fun p : W × Z => x p.2) (ν.prod ρ) :=
    hx.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hn : Measurable (fun p : W × Z => conj (u p.2 p.1)) :=
    Complex.continuous_conj.measurable.comp (hu.joint.comp measurable_swap)
  have hv : AEStronglyMeasurable (adjoint ρ u x) ν :=
    (hn.aestronglyMeasurable.mul hm).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hv).mpr
  refine (tested_int hu hx).integral_prod_right.re.congr (ae_of_all _ fun w => ?_)
  change (∫ p, tested u x p w ∂(ρ.prod ρ)).re = _
  rw [tested_product,Complex.ofReal_re]

end Average

end CircleLists.Ordered
