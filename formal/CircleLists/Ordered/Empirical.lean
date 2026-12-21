import CircleLists.Ordered.PairMean

/-! An integrable kernel nonnegative on every empirical measure is nonnegative on the original probability. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
variable {K : Z × Z → ℝ} (hk : Integrable K (ρ.prod ρ))
variable (hd : Integrable (fun z => K (z,z)) ρ)
include hk hd

theorem empirical (he : ∀ (n : ℕ) (v : Fin (n+1) → Z), 0 ≤ ∑ i, ∑ j, K (v i,v j)) :
    0 ≤ ∫ p, K p ∂(ρ.prod ρ) := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt ((∫ z, K (z,z) ∂ρ) / -(∫ p, K p ∂(ρ.prod ρ)))
  have ht := (div_lt_iff₀ (neg_pos.mpr h)).mp hn
  have hm := integral_nonneg (μ:=samples ρ (Fin (n+1)))
    (f:=fun v => ∑ i, ∑ j, K (v i,v j)) (he n)
  rw [total_mean hk hd] at hm
  have hu := nonneg_of_mul_nonneg_right hm (by positivity)
  linarith only [ht,hu]

omit hk hd in
def formEntry (A : Matrix Z Z ℂ) (x : Z → ℂ) (p : Z × Z) : ℝ :=
  (star (x p.1) * (A p.1 p.2 * x p.2)).re

omit hk hd [MeasurableSpace Z] in
theorem formEntry_sum {I : Type*} [Fintype I] (v : I → Z) (x : Z → ℂ)
    {A B : Matrix Z Z ℂ} (h : A.submatrix v v ≤ B.submatrix v v) :
    0 ≤ ∑ i, ∑ j, (formEntry B x (v i,v j) - formEntry A x (v i,v j)) := by
  have hp := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (x ∘ v))).1
  simpa only [dotProduct,Matrix.mulVec,Finset.mul_sum,Matrix.sub_apply,
    Matrix.submatrix_apply,Function.comp_apply,Pi.star_apply,Complex.re_sum,
    sub_mul,mul_sub,Complex.sub_re,formEntry] using hp

end Average

end CircleLists.Ordered
