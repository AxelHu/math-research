import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic

/-! Split off one complex eigenline of a unitary operator while keeping
a genuine unitary restriction on its orthogonal complement. -/
noncomputable section
namespace PeakFlat.UnitaryEigenSplit
open Submodule
open scoped ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem eigen_norm_one (U : V ≃ₗᵢ[ℂ] V) {v : V} {z : ℂ} (hv : v≠0) (h : U v=z • v) :
    ‖z‖=1 := by
  have H := congrArg norm h
  rw [U.norm_map,norm_smul] at H
  exact (mul_right_cancel₀ (norm_pos_iff.mpr hv).ne' (H.symm.trans (one_mul _).symm))

theorem inverse_eigen (U : V ≃ₗᵢ[ℂ] V) {v : V} {z : ℂ} (hz : z≠0) (h : U v=z • v) :
    U.symm v=z⁻¹ • v := by
  apply U.injective
  rw [U.apply_symm_apply,map_smul,h,smul_smul,inv_mul_cancel₀ hz,one_smul]

theorem orthogonal_invariant_eigenline (U : V ≃ₗᵢ[ℂ] V) {v : V} {z : ℂ}
    (hz : z≠0) (h : U v=z • v) (x : V) (hx : x∈(ℂ ∙ v)ᗮ) :
    U x∈(ℂ ∙ v)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
  have H := U.inner_map_map (U.symm v) x
  rw [U.apply_symm_apply,inverse_eigen U hz h,inner_smul_left,hx,mul_zero] at H
  exact H

def restrictIso (U : V ≃ₗᵢ[ℂ] V) (W : Submodule ℂ V)
    (hp : ∀ x∈W,U x∈W) (hn : ∀ x∈W,U.symm x∈W) : W ≃ₗᵢ[ℂ] W where
  toLinearEquiv :=
    { toFun := fun x=>⟨U x,hp x x.2⟩
      invFun := fun x=>⟨U.symm x,hn x x.2⟩
      left_inv := fun x=>Subtype.ext (U.symm_apply_apply x)
      right_inv := fun x=>Subtype.ext (U.apply_symm_apply x)
      map_add' := fun x y=>Subtype.ext (map_add U (x : V) (y : V))
      map_smul' := fun r x=>Subtype.ext (map_smul U r (x : V)) }
  norm_map' := fun x=>U.norm_map x

def restrictOrthogonalEigenline (U : V ≃ₗᵢ[ℂ] V) (v : V) (z : ℂ) (hz : z≠0) (h : U v=z • v) :
    ↥((ℂ ∙ v)ᗮ) ≃ₗᵢ[ℂ] ↥((ℂ ∙ v)ᗮ) :=
  restrictIso U _ (orthogonal_invariant_eigenline U hz h)
    (orthogonal_invariant_eigenline U.symm (inv_ne_zero hz) (inverse_eigen U hz h))

theorem exists_unitary_eigenvector [FiniteDimensional ℂ V] [Nontrivial V] (U : V ≃ₗᵢ[ℂ] V) :
    ∃ (v : V) (z : ℂ),v≠0 ∧ ‖z‖=1 ∧ U v=z • v := by
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue U.toLinearMap
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  exact ⟨v,z,hv.2,eigen_norm_one U hv.2 hv.apply_eq_smul,hv.apply_eq_smul⟩

#print axioms exists_unitary_eigenvector
#print axioms orthogonal_invariant_eigenline
end PeakFlat.UnitaryEigenSplit
