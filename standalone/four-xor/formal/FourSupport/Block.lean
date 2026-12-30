module

public import FourSupport.Projection
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-!
# Cutting a winning state at any positive eigenvalue

The projection is independent of the questions. The same observables
win on the projected ray. The resulting invariant subspace is built
from the endomorphisms of the eigenspace, not of the full register.
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse Module.End
open scoped InnerProductSpace ComplexConjugate

variable {X G : Type*} [Fintype X] [DecidableEq X] [AddCommGroup G] [Finite G]
    {D : Diagonal G} {s : G × G → Angle}
    (A : I → G → Operator X) (ψ : Space (I → X))
    (hA : ∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x))
    (hw : Wins D s A ψ) (i : I) (r : ℝ)

include hA hw in
theorem eigen_stable (a : G) (v : Space X) (hv : v ∈ eigenspace (reduced i ψ) (r : ℂ)) :
    A i a v ∈ eigenspace (reduced i ψ) (r : ℂ) := by
  rw [mem_eigenspace_iff] at hv ⊢
  rw [local_commutes hA hw i a v, hv,map_smul]

theorem eigen_projection_ne (hr : 0 < r) (he : HasEigenvalue (reduced i ψ) (r : ℂ)) :
    projected (eigenspace (reduced i ψ) (r : ℂ)) i ψ ≠ 0 := by
  obtain ⟨u,hu,hne⟩ := (Submodule.ne_bot_iff _).mp (hasEigenvalue_iff.mp he)
  apply projected_nonzero _ _ _ hu
  rw [mem_eigenspace_iff.mp hu,inner_smul_right]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (inner_self_ne_zero.mpr hne)

include hA hw

theorem cut (hr : 0 < r) (he : HasEigenvalue (reduced i ψ) (r : ℂ)) :
    let K := eigenspace (reduced i ψ) (r : ℂ)
    let φ := projected K i ψ
    let S := blockOrbit K i ψ
    φ ≠ 0 ∧ Wins D s A φ ∧ φ ∈ S ∧
    (∀ a, ∀ v ∈ S, atPlayer i (A i a) v ∈ S) ∧
    Module.finrank ℂ S ≤ Module.finrank ℂ K ^ 2 := by
  have hi := eigen_stable A ψ hA hw i r
  exact ⟨eigen_projection_ne ψ i r hr he,
    projected_wins _ i ψ hw (fun a => (hA i a).1) hi,
    projected_mem _ i ψ,fun a _ hv => block_stable _ i ψ _ (hi a) hv,
    block_dim _ i ψ⟩

theorem block (hr : 0 < r) (he : HasEigenvalue (reduced i ψ) (r : ℂ)) :
    ∃ (φ : Space (I → X)) (S : Submodule ℂ (Space (I → X))),
      φ ≠ 0 ∧ Wins D s A φ ∧ φ ∈ S ∧
      (∀ a, ∀ v ∈ S, atPlayer i (A i a) v ∈ S) ∧
      Module.finrank ℂ S ≤ Module.finrank ℂ (eigenspace (reduced i ψ) (r : ℂ)) ^ 2 :=
  ⟨_,_,cut A ψ hA hw i r hr he⟩

theorem block_unit (hr : 0 < r) (he : HasEigenvalue (reduced i ψ) (r : ℂ)) :
    ∃ (φ : Space (I → X)) (S : Submodule ℂ (Space (I → X))),
      ‖φ‖ = 1 ∧ Wins D s A φ ∧ φ ∈ S ∧
      (∀ a, ∀ v ∈ S, atPlayer i (A i a) v ∈ S) ∧
      Module.finrank ℂ S ≤ Module.finrank ℂ (eigenspace (reduced i ψ) (r : ℂ)) ^ 2 := by
  obtain ⟨φ,S,hne,hwin,hm,hstable,hdim⟩ := block A ψ hA hw i r hr he
  refine ⟨(‖φ‖ : ℂ)⁻¹ • φ,S,norm_smul_inv_norm (𝕜 := ℂ) hne,?_,
    S.smul_mem _ hm,hstable,hdim⟩
  intro z
  rw [map_smul,hwin z,smul_comm]

end FourSupport
