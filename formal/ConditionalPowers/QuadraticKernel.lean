import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weighted finite Fourier expansions may be passed through the
positive-frequency majorant by expanding the quadratic integral. -/
noncomputable section
namespace ConditionalPowers.QuadraticKernel

open MeasureTheory Finset Complex
open scoped ComplexConjugate
variable {I Y : Type*} [Fintype I] [MeasurableSpace Y]

/-- Exact quadratic-integral expansion for a finite family of
characters, with arbitrary complex coefficients. -/
theorem quadratic_integral (ν : Measure Y) (U : I → Y → ℂ) (c : I → ℂ)
    (hInt : ∀ i j, Integrable (fun y => U i y * conj (U j y)) ν) :
    (((∫ y, ‖∑ i, c i * U i y‖^2 ∂ν):ℝ):ℂ) =
      ∑ i, ∑ j, (c i * conj (c j)) * (∫ y, U i y*conj (U j y) ∂ν) := by
  let Q (i j : I) (y : Y) := (c i*conj (c j))*(U i y*conj (U j y))
  have hQ (i j : I) : Integrable (Q i j) ν := (hInt i j).const_mul _
  have hRow (i : I) : Integrable (fun y => ∑ j, Q i j y) ν :=
    integrable_finset_sum _ fun j _ => hQ i j
  rw [←integral_complex_ofReal]
  calc
    _ = ∫ y, ∑ i, ∑ j, Q i j y ∂ν := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Complex.ofReal_pow,←Complex.mul_conj',map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul]
      dsimp [Q]
      ring
    _ = _ := by
      rw [integral_finset_sum _ fun i _ => hRow i]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ fun j _ => hQ i j]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul (c i*conj (c j)) _

/-- A nonnegative envelope for pairwise kernel integrals bounds the
actual integrated squared norm by the corresponding positive pair
energy. Thus collisions or signs require no extra positivity. -/
theorem quadratic_integral_le_pair_energy (ν : Measure Y) (U : I → Y → ℂ) (c : I → ℂ)
    (B : I → I → ℝ) (hInt : ∀ i j, Integrable (fun y => U i y*conj (U j y)) ν)
    (hB : ∀ i j, ‖∫ y, U i y*conj (U j y) ∂ν‖ ≤ B i j) :
    (∫ y, ‖∑ i, c i*U i y‖^2 ∂ν) ≤ ∑ i, ∑ j, ‖c i‖*‖c j‖*B i j := by
  have nonneg : 0 ≤ ∫ y, ‖∑ i,c i*U i y‖^2 ∂ν :=
    integral_nonneg fun _ => sq_nonneg _
  calc
    _ = ‖Complex.ofReal (∫ y, ‖∑ i,c i*U i y‖^2 ∂ν)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg nonneg]
    _ ≤ _ := by
      rw [quadratic_integral ν U c hInt]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simpa only [norm_mul,Complex.norm_conj] using
        mul_le_mul_of_nonneg_left (hB i j) (mul_nonneg (norm_nonneg (c i)) (norm_nonneg (c j)))

end ConditionalPowers.QuadraticKernel
