import PeakFlat.PeakProjectionSystem
import Mathlib.Topology.Algebra.Group.Basic

/-! The fixed space of a normal rotation subgroup is invariant under the
whole orthogonal part of the IFS similarity group. -/
noncomputable section
namespace PeakFlat.FixedComponentReduction

variable {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

def fixedSpace (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) : Submodule ℝ V where
  carrier := {x | ∀ n ∈ N,U n x=x}
  zero_mem' := fun n _=>map_zero (U n)
  add_mem' := by
    intro x y hx hy n hn
    rw [map_add,hx n hn,hy n hn]
  smul_mem' := by
    intro c x hx n hn
    rw [map_smul,hx n hn]

omit [FiniteDimensional ℝ V] in
@[simp] theorem mem_fixedSpace_def (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) (x : V) :
    x∈fixedSpace U N ↔ ∀ n∈N,U n x=x := Iff.rfl

omit [FiniteDimensional ℝ V] in
theorem fixedSpace_invariant (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal]
    (g : G) (x : V) (hx : x∈fixedSpace U N) : U g x∈fixedSpace U N := by
  intro n hn
  have hgN : g⁻¹*n*g∈N := by
    simpa using (inferInstance : N.Normal).conj_mem n hn g⁻¹
  have h := hx (g⁻¹*n*g) hgN
  have e : n*g=g*(g⁻¹*n*g) := by group
  calc
    U n (U g x) = U (n*g) x := by rw [map_mul]; rfl
    _ = U g (U (g⁻¹*n*g) x) := by
      conv_lhs => rw [e,map_mul]
      rfl
    _ = U g x := congrArg (U g) h

omit [FiniteDimensional ℝ V] in
theorem fixedSpace_map_self (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal] (g : G) :
    (fixedSpace U N).map (U g).toLinearMap=fixedSpace U N := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact fixedSpace_invariant U N g x hx
  · intro hy
    refine ⟨U g⁻¹ y,fixedSpace_invariant U N g⁻¹ y hy,?_⟩
    change U g (U g⁻¹ y)=y
    calc
      _ = U (g*g⁻¹) y := by rw [map_mul]; rfl
      _ = y := by rw [mul_inv_cancel,map_one]; rfl

theorem fixedSpace_scaled_commutes (U : G →* (V ≃ₗᵢ[ℝ] V)) (N : Subgroup G) [N.Normal]
    (g : G) (r : ℝ) (x : V) :
    (r • (U g).toContinuousLinearEquiv.toContinuousLinearMap) ((fixedSpace U N).starProjection x) =
      (fixedSpace U N).starProjection ((r • (U g).toContinuousLinearEquiv.toContinuousLinearMap) x) :=
  PeakFlat.PeakProjectionSystem.scaled_isometry_projection_commutes _ _ (fixedSpace_map_self U N g) r x

#print axioms fixedSpace_scaled_commutes
end PeakFlat.FixedComponentReduction
