module

public import FourSupport.Covariance

@[expose] public section

/-!
# The operator orbit inside an invariant local subspace

Embed End(K) by first projecting orthogonally onto K. The resulting
orbit contains the projected vector and is invariant under every local
operator preserving K. Its dimension is bounded by (dim K)².
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] (K : Submodule ℂ (Space X))

def projection : Operator X := K.starProjection.toLinearMap

theorem projection_mem (v : Space X) : projection K v ∈ K :=
  (K.orthogonalProjectionOnto v).property

theorem projection_inner {u : Space X} (hu : u ∈ K) (v : Space X) :
    ⟪u,projection K v⟫_ℂ = ⟪u,v⟫_ℂ := by
  have ho := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal v) u hu
  rw [inner_sub_right] at ho
  exact (sub_eq_zero.mp ho).symm

theorem projection_commutes (B : Operator X) (hs : B.IsSymmetric)
    (hinv : ∀ v ∈ K, B v ∈ K) : Function.Commute B (projection K) := by
  intro v
  have ho : B (v - projection K v) ∈ Kᗮ := by
    rw [K.mem_orthogonal]
    intro u hu
    rw [← hs]
    exact (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal v)
      (B u) (hinv u hu)
  have he := (K.starProjection_apply_eq_zero_iff).mpr ho
  rw [map_sub,map_sub,Submodule.starProjection_eq_self_iff.mpr
    (hinv _ (projection_mem K v))] at he
  exact (sub_eq_zero.mp he).symm

def extend : Module.End ℂ K →ₗ[ℂ] Operator X where
  toFun L := K.subtype.comp (L.comp K.orthogonalProjectionOnto.toLinearMap)
  map_add' A B := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,LinearMap.add_apply,map_add]
  map_smul' c A := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem extend_id : extend K LinearMap.id = projection K := rfl

theorem extend_comp (B : Operator X) (hinv : ∀ v ∈ K, B v ∈ K) (L : Module.End ℂ K) :
    extend K ((B.restrict hinv).comp L) = B.comp (extend K L) := rfl

variable [DecidableEq X] (i : I) (ψ : Space (I → X))

def projected : Space (I → X) := atPlayer i (projection K) ψ

def blockOrbit : Submodule ℂ (Space (I → X)) :=
  LinearMap.range (((action i).flip ψ).comp (extend K))

theorem projected_mem : projected K i ψ ∈ blockOrbit K i ψ := ⟨LinearMap.id,rfl⟩

theorem block_stable (B : Operator X) (hinv : ∀ v ∈ K, B v ∈ K)
    {v} (hv : v ∈ blockOrbit K i ψ) : atPlayer i B v ∈ blockOrbit K i ψ := by
  obtain ⟨L,rfl⟩ := hv
  exact ⟨(B.restrict hinv).comp L,at_apply i B (extend K L) ψ⟩

theorem block_dim :
    Module.finrank ℂ (blockOrbit K i ψ) ≤ Module.finrank ℂ K ^ 2 := by
  refine (LinearMap.finrank_range_le (((action i).flip ψ).comp (extend K))).trans_eq ?_
  rw [Module.finrank_linearMap,sq]

theorem projected_nonzero {u : Space X} (hu : u ∈ K)
    (hpos : ⟪u,reduced i ψ u⟫_ℂ ≠ 0) : projected K i ψ ≠ 0 := by
  have he : (outer u u).comp (projection K) = outer u u := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,outer_apply,outer_apply,projection_inner K hu]
  intro hz
  apply hpos
  rw [reduced_inner,← he,at_apply]
  change ⟪ψ,atPlayer i (outer u u) (projected K i ψ)⟫_ℂ = 0
  rw [hz,map_zero,inner_zero_right]

theorem projected_wins {G : Type*} [AddCommGroup G] {D : Diagonal G}
    {s : G × G → Angle} {A : I → G → Operator X}
    (hw : Wins D s A ψ) (hs : ∀ a, (A i a).IsSymmetric)
    (hinv : ∀ a, ∀ v ∈ K, A i a v ∈ K) : Wins D s A (projected K i ψ) := by
  intro z
  rw [projected,intertwine i _ (projection K) (projection K)
    (projection_commutes K _ (hs _) (hinv _)),hw z,map_smul]

end FourSupport
