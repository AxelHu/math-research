import PeakFlat.UnitaryEigenSplit

/-! Every scalar observation of a finite-dimensional complex unitary
orbit is a finite sum of unit-modulus exponentials. -/
noncomputable section
namespace PeakFlat.UnitaryScalarExpansion
open Finset Submodule PeakFlat.UnitaryEigenSplit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem iterate_add_unitary (U : V ≃ₗᵢ[ℂ] V) (x y : V) (n : ℕ) :
    ((U : V→V)^[n]) (x+y)=((U : V→V)^[n]) x+((U : V→V)^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

theorem iterate_eigen_unitary (U : V ≃ₗᵢ[ℂ] V) (x : V) (z c : ℂ) (h : U x=z • x) (n : ℕ) :
    ((U : V→V)^[n]) (c • x)=(c*z^n) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,map_smul,h,smul_smul,pow_succ,mul_assoc]

theorem iterate_restrictIso (U : V ≃ₗᵢ[ℂ] V) (W : Submodule ℂ V)
    (hp : ∀ x∈W,U x∈W) (hn : ∀ x∈W,U.symm x∈W) (x : W) (n : ℕ) :
    (((restrictIso U W hp hn : W→W)^[n]) x : V)=((U : V→V)^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg U ih

universe u

theorem finite_unitary_expansion_aux (d : ℕ) : ∀ (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V], Module.finrank ℂ V=d →
    ∀ (U : V ≃ₗᵢ[ℂ] V) (ℓ : V →ₗ[ℂ] ℂ) (x : V),
      ∃ (N : ℕ) (a z : Fin N→ℂ),(∀ i,‖z i‖=1) ∧
        ∀ n : ℕ,ℓ (((U:V→V)^[n]) x)=∑ i,a i*(z i)^n := by
  induction d with
  | zero =>
    intro V _ _ _ H U ℓ x
    haveI : Subsingleton V := Module.finrank_zero_iff.mp H
    refine ⟨0,Fin.elim0,Fin.elim0,fun i=>i.elim0,fun n=>?_⟩
    rw [Subsingleton.elim (((U:V→V)^[n]) x) 0,map_zero]
    simp
  | succ d ih =>
    intro V _ _ _ H U ℓ x
    haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=ℂ) (by rw [H]; omega)
    obtain ⟨v,z,hv,hz,hU⟩ := exists_unitary_eigenvector U
    have hz0 : z≠0 := by
      intro E
      simp [E] at hz
    let W := (ℂ ∙ v)ᗮ
    letI : Fact (Module.finrank ℂ V=d+1) := ⟨H⟩
    have hdW : Module.finrank ℂ W=d := Submodule.finrank_orthogonal_span_singleton hv
    let y : W := ⟨x-(ℂ ∙ v).starProjection x,Submodule.sub_starProjection_mem_orthogonal _⟩
    let U' := restrictOrthogonalEigenline U v z hz0 hU
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((ℂ ∙ v).starProjection_apply_mem x)
    have hx : x=a • v+(y : V) := by dsimp only [y]; rw [ha]; abel
    obtain ⟨N,c,w,hw,hM⟩ := ih W hdW U' (ℓ.comp W.subtype) y
    refine ⟨N+1,Fin.cases (a*ℓ v) c,Fin.cases z w,fun i=>?_,fun n=>?_⟩
    · refine Fin.cases ?_ (fun i=>?_) i
      · simpa only [Fin.cases_zero] using hz
      · simpa only [Fin.cases_succ] using hw i
    · rw [hx,iterate_add_unitary,iterate_eigen_unitary U v z a hU,map_add,map_smul,smul_eq_mul,
        Fin.sum_univ_succ]
      simp only [Fin.cases_zero,Fin.cases_succ]
      have h' : ℓ (((U:V→V)^[n]) (y:V))=∑ i,c i*(w i)^n := by
        have hMPrime := hM n
        change ℓ ((((U' : W→W)^[n]) y : W) : V)=_ at hMPrime
        exact (congrArg ℓ (iterate_restrictIso U W
          (orthogonal_invariant_eigenline U hz0 hU)
          (orthogonal_invariant_eigenline U.symm (inv_ne_zero hz0) (inverse_eigen U hz0 hU))
          y n)).symm.trans hMPrime
      rw [h']
      ring

theorem finite_unitary_scalar_expansion {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (U : V ≃ₗᵢ[ℂ] V) (ℓ : V→ₗ[ℂ] ℂ) (x : V) :
    ∃ (N : ℕ) (a z : Fin N→ℂ),(∀ i,‖z i‖=1) ∧
      ∀ n : ℕ,ℓ (((U:V→V)^[n]) x)=∑ i,a i*(z i)^n :=
  finite_unitary_expansion_aux _ V rfl U ℓ x

#print axioms finite_unitary_scalar_expansion
end PeakFlat.UnitaryScalarExpansion
