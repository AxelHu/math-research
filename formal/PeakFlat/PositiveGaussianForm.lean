import PeakFlat.AnisotropicGaussian
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

/-! Uniformly elliptic symmetric quadratic symbols admit an invertible
Gaussian square root with quantitative determinant and inverse control. -/
noncomputable section
namespace PeakFlat.PositiveGaussianForm
open Module Finset Complex
open scoped RealInnerProductSpace FourierTransform
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem positive_form_root (T : V→L[ℝ] V) (hS : T.toLinearMap.IsSymmetric)
    {a B : ℝ} (ha : 0<a)
    (hLo : ∀ x,a*‖x‖^2≤ inner ℝ (T x) x)
    (hHi : ∀ x,inner ℝ (T x) x≤B*‖x‖^2) :
    ∃ L : V≃L[ℝ] V, (∀ x,‖L x‖^2=inner ℝ (T x) x) ∧
      ‖(L.symm : V→L[ℝ] V).adjoint‖≤(Real.sqrt a)⁻¹ ∧
      |LinearMap.det L.toLinearEquiv.toLinearMap|≤Real.sqrt B^finrank ℝ V := by
  classical
  let n := finrank ℝ V
  let b := hS.eigenvectorBasis (n:=n) rfl
  let e := hS.eigenvalues (n:=n) rfl
  have hb (i : Fin n) : ‖b i‖=1 := b.orthonormal.norm_eq_one i
  have hT (i : Fin n) : T (b i)=e i • b i := hS.apply_eigenvectorBasis rfl i
  have hE (i : Fin n) : a≤e i ∧ e i≤B := by
    have E₁ := hLo (b i)
    have E₂ := hHi (b i)
    rw [hT,real_inner_smul_left,real_inner_self_eq_norm_sq,hb,one_pow,mul_one,mul_one] at E₁ E₂
    exact ⟨E₁,E₂⟩
  let s (i : Fin n) := Real.sqrt (e i)
  have hs (i : Fin n) : s i*s i=e i := Real.mul_self_sqrt (ha.le.trans (hE i).1)
  let m : V→ₗ[ℝ] V := b.toBasis.constr ℝ (fun i=>s i • b i)
  let C := m.toContinuousLinearMap
  have hm (i : Fin n) : C (b i)=s i • b i := b.toBasis.constr_basis ℝ (fun j=>s j • b j) i
  have hsym : C.adjoint=C := by
    have H (i j : Fin n) : inner ℝ (b j) (C.adjoint (b i))=inner ℝ (b j) (C (b i)) := by
      rw [C.adjoint_inner_right,hm,hm,real_inner_smul_left,real_inner_smul_right]
      by_cases h : i=j
      · subst j
        rfl
      · have hz : inner ℝ (b j) (b i)=0 := b.orthonormal.inner_eq_zero (Ne.symm h)
        rw [hz,mul_zero,mul_zero]
    apply ContinuousLinearMap.ext
    intro x
    have E : C.adjoint.toLinearMap=C.toLinearMap := by
      apply b.toBasis.ext
      intro i
      exact InnerProductSpace.ext_inner_left_basis b.toBasis (fun j=>H i j)
    exact congrArg (fun f : V→ₗ[ℝ] V=>f x) E
  have hC₂ : C.comp C=T := by
    have E : (C.comp C).toLinearMap=T.toLinearMap := by
      apply b.toBasis.ext
      intro i
      change C (C (b i))=T (b i)
      rw [hm,C.map_smul,hm,smul_smul,hs,hT]
    exact ContinuousLinearMap.ext (fun x=>congrArg (fun f : V→ₗ[ℝ] V=>f x) E)
  have hEq (x : V) : ‖C x‖^2=inner ℝ (T x) x := by
    rw [C.apply_norm_sq_eq_inner_adjoint_left,hsym,hC₂]
    rfl
  have hIn : Function.Injective m := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have e₀ : C x=0 := hx
    have hx0 := hLo x
    rw [←hEq,e₀,norm_zero,zero_pow (by decide)] at hx0
    have hx' : ‖x‖=0 := by
      by_contra hn
      exact (not_le_of_gt (mul_pos ha (sq_pos_of_ne_zero hn))) hx0
    exact (Submodule.mem_bot ℝ).mpr (norm_eq_zero.mp hx')
  let L := (LinearEquiv.ofInjectiveEndo m hIn).toContinuousLinearEquiv
  have hEqL (x : V) : ‖L x‖^2=inner ℝ (T x) x := hEq x
  have hInv : ‖(L.symm : V→L[ℝ] V)‖≤(Real.sqrt a)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y=>?_
    have hL := hLo (L.symm y)
    rw [←hEqL,L.apply_symm_apply] at hL
    have hl' : Real.sqrt a*‖L.symm y‖≤‖y‖ := by
      apply le_of_sq_le_sq
      · rwa [mul_pow,Real.sq_sqrt ha.le]
      · positivity
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr ha)).mpr (by simpa only [mul_comm] using hl')
  have hAdj : ‖(L.symm : V→L[ℝ] V).adjoint‖≤(Real.sqrt a)⁻¹ := by
    exact (LinearIsometryEquiv.norm_map _ _).trans_le hInv
  have hMatrix : LinearMap.toMatrix b.toBasis b.toBasis m=Matrix.diagonal s := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (C (b j)) i=_
    rw [hm,map_smul,Finsupp.smul_apply]
    change s j • (b.toBasis.repr (b.toBasis j)) i=_
    rw [b.toBasis.repr_self]
    by_cases hij : i=j
    · subst j
      simp
    · simp [hij]
  have hDet : LinearMap.det m=∏ i,s i := by
    rw [←LinearMap.det_toMatrix b.toBasis,hMatrix,Matrix.det_diagonal]
  refine ⟨L,hEqL,hAdj,?_⟩
  change |LinearMap.det m|≤_
  rw [hDet,abs_of_nonneg (Finset.prod_nonneg (fun i _=>Real.sqrt_nonneg _))]
  calc
    _ ≤ ∏ _ : Fin n,Real.sqrt B := Finset.prod_le_prod (fun i _=>Real.sqrt_nonneg (e i))
      (fun i _=>Real.sqrt_le_sqrt (hE i).2)
    _ = _ := by simp [n]

#print axioms positive_form_root
end PeakFlat.PositiveGaussianForm
