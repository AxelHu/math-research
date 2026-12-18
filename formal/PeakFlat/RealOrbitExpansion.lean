import PeakFlat.RealUnitaryComplexification

/-! Scalar observations of actual powers of a scaled real orthogonal
operator are exact complex exponential sums, with all bases having
the same prescribed modulus. -/
noncomputable section
namespace PeakFlat.RealOrbitExpansion
open Finset PeakFlat.UnitaryScalarExpansion PeakFlat.RealUnitaryComplexification

theorem includeReal_inner {I : Type*} [Fintype I] (x y : EuclideanSpace ℝ I) :
    inner ℂ (includeReal x) (includeReal y) = (inner ℝ x y : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have H := congrArg Complex.ofReal (EuclideanSpace.inner_eq_star_dotProduct x y)
  change (inner ℝ x y : ℂ) = _ at H
  rw [H]
  unfold dotProduct
  simp only [Pi.star_apply,star_trivial]
  change (∑ i,((y i:ℝ):ℂ)*star ((x i:ℝ):ℂ))=↑(∑ i,y i*x i)
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul]

theorem euclidean_scalar_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) (x y : EuclideanSpace ℝ I) :
    ∃ (N : ℕ) (a z : Fin N→ℂ),(∀ i,‖z i‖=1) ∧
      ∀ n : ℕ,(inner ℝ y (((U:EuclideanSpace ℝ I→EuclideanSpace ℝ I)^[n]) x):ℂ)=
        ∑ i,a i*(z i)^n := by
  let ℓ := (innerSL ℂ (includeReal y)).toLinearMap
  obtain ⟨N,a,z,hz,H⟩ :=
    finite_unitary_scalar_expansion (complexifiedUnitary U) ℓ (includeReal x)
  refine ⟨N,a,z,hz,fun n=>?_⟩
  have h := H n
  rw [complexifiedUnitary_iterate] at h
  exact (includeReal_inner y _).symm.trans h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem real_orthogonal_scalar_expansion (U : V ≃ₗᵢ[ℝ] V) (x y : V) :
    ∃ (N : ℕ) (a z : Fin N→ℂ),(∀ i,‖z i‖=1) ∧
      ∀ n : ℕ,(inner ℝ y (((U:V→V)^[n]) x):ℂ)=∑ i,a i*(z i)^n := by
  let P := (stdOrthonormalBasis ℝ V).repr
  let U' := (P.symm.trans U).trans P
  have hEval (x : V) : U' (P x)=P (U x) := by
    change P (U (P.symm (P x)))=P (U x)
    rw [P.symm_apply_apply]
  have hN (n : ℕ) : ((U':_→_)^[n]) (P x)=P (((U:V→V)^[n]) x) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,hEval]
  obtain ⟨N,a,z,hz,H⟩ := euclidean_scalar_expansion U' (P x) (P y)
  refine ⟨N,a,z,hz,fun n=>?_⟩
  have h := H n
  rwa [hN,P.inner_map_map] at h

omit [FiniteDimensional ℝ V] in
theorem real_scaled_orthogonal_iterate (U : V ≃ₗᵢ[ℝ] V) (s : ℝ) (x : V) (n : ℕ) :
    ((fun v=>s • U v)^[n]) x=s^n • (((U : V→V)^[n]) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_smul,smul_smul,pow_succ']

theorem real_scaled_orthogonal_expansion (U : V ≃ₗᵢ[ℝ] V) (s : ℝ) (hs : 0≤s) (x y : V) :
    ∃ (N : ℕ) (a z : Fin N→ℂ),(∀ i,‖z i‖=s) ∧
      ∀ n : ℕ,(inner ℝ y (((fun v=>s • U v)^[n]) x):ℂ)=∑ i,a i*(z i)^n := by
  obtain ⟨N,a,z,hZ,H⟩ := real_orthogonal_scalar_expansion U x y
  refine ⟨N,a,fun i=>(s:ℂ)*z i,fun i=>?_,fun n=>?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs,hZ, mul_one]
  · rw [real_scaled_orthogonal_iterate,inner_smul_right]
    push_cast
    rw [H,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow]
    ring

#print axioms real_scaled_orthogonal_expansion
end PeakFlat.RealOrbitExpansion
