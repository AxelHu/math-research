import DependentRotations.WeakDerivativeZero

/-!
# Differentiability of the determinant after a real linear map
-/

noncomputable section
namespace DependentRotations.Mixing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem differentiableAt_product {ι : Type*} (s : Finset ι) (a : ι → V → ℂ) (x : V)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, a i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableAt_const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (ha i).mul ih

variable {m : ℕ} [FiniteDimensional ℝ V]
  (F : V →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)

theorem differentiable_shift_det (U : V) :
    DifferentiableAt ℝ (fun Y => Matrix.det (1 + F Y)) U := by
  have he (i j : Fin m) : DifferentiableAt ℝ (fun Y => F Y i j) U :=
    (LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℂ i j).comp F)).differentiableAt
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.fun_mul (differentiableAt_const _)
  apply differentiableAt_product
  intro j
  simp only [Matrix.add_apply]
  exact (differentiableAt_const _).add (he _ _)

theorem continuous_linear_det : Continuous fun Y => Matrix.det (F Y) :=
  F.continuous_of_finiteDimensional.matrix_det

end DependentRotations.Mixing
