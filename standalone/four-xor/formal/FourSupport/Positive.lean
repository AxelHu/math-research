module

public import FourSupport.Maximum

@[expose] public section

/-!
# Positivity and the existence of a nonzero block

The reduced form is a squared norm of a one-site operation. Its diagonal
sum is the squared norm of the joint state, so for a nonzero state at
least one basis vector has positive quadratic form.
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse Finset Module.End
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X] (i : I) (ψ : Space (I → X))

theorem reduced_square (v u : Space X) (hu : ‖u‖ = 1) :
    ⟪v,reduced i ψ v⟫_ℂ = (‖atPlayer i (outer u v) ψ‖ : ℂ)^2 := by
  have hi : ⟪u,u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,hu,RCLike.ofReal_one,one_pow]
  have he : (outer v u).comp (outer u v) = outer v v := by
    apply LinearMap.ext
    intro w
    rw [LinearMap.comp_apply,outer_apply,outer_apply,outer_apply,inner_smul_right,hi,mul_one]
  rw [reduced_inner,← he,at_apply,← at_adjoint i (outer_adjoint u v),
    inner_self_eq_norm_sq_to_K]
  rfl

theorem reduced_positive (v : Space X) : 0 ≤ ray (reduced i ψ) v := by
  by_cases hv : v = 0
  · simp [hv,ray]
  rw [ray,reduced_square i ψ v _ (norm_smul_inv_norm (𝕜 := ℂ) hv),
    ← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_nonneg _

theorem ket_unit (x : X) : ‖ket x‖ = 1 := by
  have he := inner_self_eq_norm_sq (𝕜 := ℂ) (ket x)
  rw [inner_ket,ite_eq_left rfl,RCLike.one_re] at he
  nlinarith only [he,norm_nonneg (ket x)]

theorem positive_diagonal (hψ : ψ ≠ 0) : ∃ x : X, 0 < ray (reduced i ψ) (ket x) := by
  have he := congrArg Complex.re (reduced_trace i ψ)
  rw [Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re] at he
  by_contra! hn
  have hz : (∑ x, ray (reduced i ψ) (ket x)) ≤ 0 := sum_nonpos fun x _ => hn x
  exact (sq_pos_of_pos (norm_pos_iff.mpr hψ)).not_ge (he.symm.le.trans hz)

theorem positive_eigenvalue (hψ : ψ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ HasEigenvalue (reduced i ψ) (r : ℂ) := by
  obtain ⟨x,hx⟩ := positive_diagonal i ψ hψ
  exact positive_maximum _ (reduced_symmetric i ψ) (ket x) (ket_unit x) hx

theorem nonempty_block {G : Type*} [AddCommGroup G] [Finite G] {D : Diagonal G}
    {s : G × G → Angle} {A : I → G → Operator X}
    (hA : ∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x))
    (hw : Wins D s A ψ) (hψ : ψ ≠ 0) :
    ∃ (r : ℝ) (φ : Space (I → X)) (S : Submodule ℂ (Space (I → X))),
      0 < r ∧ HasEigenvalue (reduced i ψ) (r : ℂ) ∧
      ‖φ‖ = 1 ∧ Wins D s A φ ∧ φ ∈ S ∧
      (∀ a, ∀ v ∈ S, atPlayer i (A i a) v ∈ S) ∧
      Module.finrank ℂ S ≤ Module.finrank ℂ (eigenspace (reduced i ψ) (r : ℂ)) ^ 2 := by
  obtain ⟨r,hr,he⟩ := positive_eigenvalue i ψ hψ
  obtain ⟨φ,S,hs⟩ := block_unit A ψ hA hw i r hr he
  exact ⟨r,φ,S,hr,he,hs⟩

end FourSupport
