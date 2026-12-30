module

public import FourSupport.Weight

@[expose] public section

/-!
# Sharp dimension of a spectral block

An operator killing the shared vector at one site vanishes on the range
of that site's reduced operator. Consequently the action map on a block
of nonzero eigenvalue is injective, giving equality in the bound for
the orbit under all endomorphisms of the block.
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse Finset Module.End
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem inner_rep (B : Operator X) (w : Space X) :
    ∃ y : Space X, ∀ v, ⟪y,v⟫_ℂ = ⟪w,B v⟫_ℂ := by
  let y : Space X := WithLp.toLp 2 fun x => ⟪B (ket x),w⟫_ℂ
  have hk (x : X) : ⟪y,ket x⟫_ℂ = ⟪w,B (ket x)⟫_ℂ := by
    rw [← inner_conj_symm,ket_inner]
    exact inner_conj_symm _ _
  refine ⟨y,fun v => ?_⟩
  rw [← ket_expand v]
  simp only [map_sum,inner_sum,map_smul,inner_smul_right,hk]

variable (i : I) (ψ : Space (I → X))

theorem kills_reduced (B : Operator X) (hz : atPlayer i B ψ = 0) (u : Space X) :
    B (reduced i ψ u) = 0 := by
  apply ext_inner_left ℂ
  intro w
  obtain ⟨y,hy⟩ := inner_rep B w
  have ho : outer u y = (outer u w).comp B := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,outer_apply,outer_apply,hy]
  rw [← hy,reduced_inner,ho,at_apply,hz,map_zero,inner_zero_right,inner_zero_right]

theorem block_dim_eq (r : ℝ) (hr : r ≠ 0) :
    let E := eigenspace (reduced i ψ) (r : ℂ)
    Module.finrank ℂ (blockOrbit E i ψ) = Module.finrank ℂ E ^ 2 := by
  let E := eigenspace (reduced i ψ) (r : ℂ)
  let F := ((action i).flip ψ).comp (extend E)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro L hL
    apply LinearMap.ext
    intro u
    have hz := kills_reduced i ψ (extend E L) hL u
    rw [mem_eigenspace_iff.mp u.property,map_smul] at hz
    have h0 := (smul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hr)
    change (L (E.orthogonalProjectionOnto u) : Space X) = 0 at h0
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h0
    exact Subtype.ext h0
  change Module.finrank ℂ F.range = _
  rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_linearMap,sq]

end FourSupport
