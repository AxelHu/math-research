import CircleLists.Integral.Fibre

/-! Real rescaling and the input test on general measures. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {f : I → X → ℂ} {g : I → Y → ℂ} {P : I → X × Y → ℂ} {m : I → ℕ}

theorem scale_energy (μ : Measure X) (c : I → ℝ) (f : I → X → ℂ) (i : I) :
    energy μ (scaleFamily c f i) = c i ^ 2 * energy μ (f i) := by
  simp only [energy, scaleFamily, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, integral_const_mul]

theorem scale_orthogonal (c : I → ℝ) (h : Orthogonal μ m f) :
    Orthogonal μ m (scaleFamily c f) := by
  intro i j he hij
  have ht (x : X) : scaleFamily c f i x * conj (scaleFamily c f j x) =
      ((c i : ℂ) * conj (c j : ℂ)) * (f i x * conj (f j x)) := by
    simp only [scaleFamily, map_mul]
    ring
  simp_rw [ht]
  erw [integral_const_mul ((c i : ℂ) * conj (c j : ℂ)) (fun x => f i x * conj (f j x)),
    h i j he hij, mul_zero]

theorem scale_test (μ : Measure X) (ν : Measure Y) (P : I → X × Y → ℂ)
    (V : X × Y → ℂ) (f : I → X → ℂ) (g : I → Y → ℂ)
    (c : I → ℝ) (i : I) :
    (∫ z, (test P (scaleFamily c f) g i z * V z).re ∂μ.prod ν) =
    c i * ∫ z, (test P f g i z * V z).re ∂μ.prod ν := by
  have ht (z : X × Y) : test P (scaleFamily c f) g i z * V z =
      (c i : ℂ) * (test P f g i z * V z) := by
    simp only [scaleFamily, test]
    ring
  simp_rw [ht, Complex.re_ofReal_mul, integral_const_mul]

end CircleLists.Integral
