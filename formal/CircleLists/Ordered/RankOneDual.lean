import CircleLists.Ordered.CompressedIntegral

/-! The pointwise real Young inequality on a complex rank-one image, with no normalized measure. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W : Type*} [Fintype Z] [MeasurableSpace W] {ν : Measure W}
variable {u : W → Z → ℂ} {b : W → ℂ}

theorem square_form (x v : Z → ℂ) :
    star x ⬝ᵥ (square v *ᵥ x) = (Complex.normSq (star x ⬝ᵥ v) : ℂ) := by
  rw [square,vecMulVec_mulVec,dotProduct_smul]
  change (star x ⬝ᵥ v) * (star v ⬝ᵥ x) = _
  rw [star_dotProduct v x,Complex.star_def,Complex.mul_conj]

theorem rank_one_young (x v : Z → ℂ) (a : ℂ) (c : ℝ) :
    2*c*((star x ⬝ᵥ v)*a).re ≤ (star x ⬝ᵥ (square v *ᵥ x)).re + c^2*‖a‖^2 := by
  rw [square_form,Complex.ofReal_re,Complex.sq_norm]
  generalize (star x ⬝ᵥ v) = t
  rw [Complex.mul_re,Complex.normSq_apply,Complex.normSq_apply]
  nlinarith [sq_nonneg (t.re-c*a.re),sq_nonneg (t.im+c*a.im)]

theorem int_prod (hu : ∀ z, MemLp (fun w => u w z) 2 ν) (hb : MemLp b 2 ν)
    (x : Z → ℂ) : Integrable (fun w => (star x ⬝ᵥ u w) * b w) ν := by
  simp only [dotProduct,Finset.sum_mul,mul_assoc]
  exact integrable_finset_sum _ (fun z _ => ((hu z).integrable_mul hb).const_mul _)

theorem int_form {A : W → Matrix Z Z ℂ} (ha : finiteEntries ν A) (x : Z → ℂ) :
    Integrable (fun w => star x ⬝ᵥ (A w *ᵥ x)) ν := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact integrable_finset_sum _ (fun z _ => integrable_finset_sum _ (fun y _ =>
    ((ha z y).mul_const _).const_mul _))

theorem int_norm_sq (hb : MemLp b 2 ν) :
    Integrable (fun w => ‖b w‖^2) ν := by
  simpa only [sq,Pi.mul_def] using hb.norm.integrable_mul hb.norm

end Average

end CircleLists.Ordered
