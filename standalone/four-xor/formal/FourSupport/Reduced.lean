module

public import FourSupport.Orbit

@[expose] public section

/-!
# The one-player reduced operator

The defining identity is ⟪u, ρv⟫ = ⟪ψ, (|v⟩⟨u|)ᵢ ψ⟫.
This fixes the convention for complex conjugation. We establish
self-adjointness and the diagonal sum directly on the tensor basis.
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse Finset
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X]

def outer (v u : Space X) : Operator X where
  toFun w := ⟪u,w⟫_ℂ • v
  map_add' x y := by rw [inner_add_right,add_smul]
  map_smul' c w := by rw [inner_smul_right,mul_smul,RingHom.id_apply]

theorem outer_apply (v u w : Space X) : outer v u w = ⟪u,w⟫_ℂ • v := rfl

theorem outer_add (v w u : Space X) : outer (v+w) u = outer v u + outer w u :=
  LinearMap.ext fun _ => smul_add _ _ _

theorem outer_smul (c : ℂ) (v u : Space X) : outer (c • v) u = c • outer v u :=
  LinearMap.ext fun _ => smul_comm _ _ _

theorem outer_adjoint (v u x y : Space X) :
    ⟪outer v u x,y⟫_ℂ = ⟪x,outer u v y⟫_ℂ := by
  rw [outer_apply,outer_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

variable [DecidableEq X]

theorem ket_inner (x : X) (v : Space X) : ⟪ket x,v⟫_ℂ = v.ofLp x := by
  rw [ket,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem outer_expand (v u : Space X) :
    outer v u = ∑ x, conj (u.ofLp x) • outer v (ket x) := by
  apply op_ext
  intro y
  rw [LinearMap.sum_apply, outer_apply, ← inner_conj_symm, ket_inner]
  simp only [LinearMap.smul_apply,outer_apply,ket_inner,ket_apply,
    ite_smul,one_smul,zero_smul,smul_ite,smul_zero,sum_ite_eq',mem_univ,ite_true]

theorem outer_sum : ∑ x : X, outer (ket x) (ket x) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply,outer_apply,ket_inner,ket_expand,LinearMap.id_apply]

variable (i : I) (ψ : Space (I → X))

def reduced : Operator X where
  toFun v := WithLp.toLp 2 fun x => ⟪ψ, action i (outer v (ket x)) ψ⟫_ℂ
  map_add' u v := by
    apply PiLp.ext
    intro x
    simp only [outer_add,map_add,LinearMap.add_apply,inner_add_right,PiLp.add_apply]
  map_smul' c v := by
    apply PiLp.ext
    intro x
    simp only [outer_smul,map_smul,LinearMap.smul_apply,inner_smul_right,PiLp.smul_apply,
      smul_eq_mul,RingHom.id_apply]

theorem reduced_entry (x : X) (v : Space X) :
    (reduced i ψ v).ofLp x = ⟪ψ,atPlayer i (outer v (ket x)) ψ⟫_ℂ := rfl

theorem reduced_inner (u v : Space X) :
    ⟪u,reduced i ψ v⟫_ℂ = ⟪ψ,atPlayer i (outer v u) ψ⟫_ℂ := by
  change _ = ⟪ψ,action i (outer v u) ψ⟫_ℂ
  rw [outer_expand]
  conv_lhs => lhs; rw [← ket_expand u]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,ket_inner,reduced_entry]
  rfl

theorem reduced_symmetric : (reduced i ψ).IsSymmetric := by
  intro u v
  rw [← inner_conj_symm, reduced_inner,reduced_inner,inner_conj_symm]
  exact at_adjoint i (outer_adjoint u v) ψ ψ

theorem reduced_trace :
    (∑ x, ⟪ket x,reduced i ψ (ket x)⟫_ℂ) = (‖ψ‖ : ℂ)^2 := by
  simp only [reduced_inner]
  change (∑ x, ⟪ψ,action i (outer (ket x) (ket x)) ψ⟫_ℂ) = _
  rw [← inner_sum,← LinearMap.sum_apply,← map_sum,outer_sum]
  change ⟪ψ,atPlayer i LinearMap.id ψ⟫_ℂ = _
  rw [at_id,LinearMap.id_apply,inner_self_eq_norm_sq_to_K]
  rfl

end FourSupport
