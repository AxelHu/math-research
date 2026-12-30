module

public import FourSupport.Positive

@[expose] public section

/-!
# Spectral weights

For a projection at a single site, the reduced operator compresses on
both sides. On an eigenspace this is the scalar times the projector,
and the squared norm retained is the eigenvalue times its multiplicity.
The input vector need not be normalized.
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse Finset Module.End
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] (K : Submodule ℂ (Space X))

theorem projection_symmetric : (projection K).IsSymmetric :=
  fun u v => K.inner_starProjection_left_eq_right u v

theorem projection_idem (v : Space X) : projection K (projection K v) = projection K v :=
  Submodule.starProjection_eq_self_iff.mpr (projection_mem K v)

theorem projection_outer {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K) :
    projection K = ∑ j, outer (e j : Space X) (e j : Space X) := by
  apply LinearMap.ext
  intro v
  change K.subtype (K.orthogonalProjectionOnto v) = _
  rw [e.orthogonalProjectionOnto_apply_eq_sum,map_sum,LinearMap.sum_apply]
  exact sum_congr rfl fun j _ => K.subtype.map_smul _ (e j)

variable [DecidableEq X] (i : I) (ψ : Space (I → X))

theorem projection_expectation :
    ⟪ψ,atPlayer i (projection K) ψ⟫_ℂ = (‖projected K i ψ‖ : ℂ)^2 := by
  have hp : (projection K).comp (projection K) = projection K :=
    LinearMap.ext (projection_idem K)
  rw [← hp,at_apply,← at_adjoint i (projection_symmetric K),inner_self_eq_norm_sq_to_K]
  rfl

theorem reduced_projected (v : Space X) :
    reduced i (projected K i ψ) v = projection K (reduced i ψ (projection K v)) := by
  apply ext_inner_left ℂ
  intro u
  have he : (projection K).comp ((outer v u).comp (projection K)) =
      outer (projection K v) (projection K u) := by
    apply LinearMap.ext
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,outer_apply,outer_apply,
      map_smul,projection_symmetric K u w]
  rw [reduced_inner,projected,at_adjoint i (projection_symmetric K),
    ← at_apply i (outer v u),← at_apply,he,← reduced_inner,projection_symmetric K]

variable (r : ℝ)

theorem eigen_reduction (v : Space X) :
    let E := eigenspace (reduced i ψ) (r : ℂ)
    reduced i (projected E i ψ) v = (r : ℂ) • projection E v := by
  let E := eigenspace (reduced i ψ) (r : ℂ)
  dsimp only
  rw [reduced_projected,mem_eigenspace_iff.mp (projection_mem E v),map_smul,projection_idem]

theorem weight :
    let E := eigenspace (reduced i ψ) (r : ℂ)
    ‖projected E i ψ‖^2 = r * (Module.finrank ℂ E : ℝ) := by
  let E := eigenspace (reduced i ψ) (r : ℂ)
  let e := stdOrthonormalBasis ℂ E
  have hv (j) : ⟪(e j : Space X),reduced i ψ (e j)⟫_ℂ = (r : ℂ) := by
    rw [mem_eigenspace_iff.mp (e j).property,inner_smul_right]
    have hj : ⟪(e j : Space X),(e j : Space X)⟫_ℂ = 1 :=
      (e.inner_eq_ite j j).trans (ite_eq_left rfl)
    rw [hj,mul_one]
  dsimp only
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← projection_expectation E i ψ]
  change ⟪ψ,action i (projection E) ψ⟫_ℂ = _
  rw [projection_outer E e,map_sum,LinearMap.sum_apply,inner_sum]
  refine (sum_congr rfl fun j _ => (reduced_inner i ψ _ _).symm.trans (hv j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_comm]

end FourSupport
