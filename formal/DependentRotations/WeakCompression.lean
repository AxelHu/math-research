import DependentRotations.WeakEigen

/-!
# A linear compression to an invariant complex subspace
-/

noncomputable section
namespace DependentRotations.Mixing
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}
  (p : V →ₗ[ℂ] W)

/-- Extend restriction linearly to every operator using a projection. -/
def compression : End ℂ V →ₗ[ℂ] End ℂ W where
  toFun X := p.comp (X.comp W.subtype)
  map_add' := by
    intro X Y
    rw [LinearMap.add_comp,LinearMap.comp_add]
  map_smul' := by
    intro c X
    rw [LinearMap.smul_comp,LinearMap.comp_smul]
    rfl

theorem compression_one (hp : ∀ x : W, p x.val = x) : compression p 1 = 1 := by
  apply LinearMap.ext
  exact hp

theorem compression_mul (hp : ∀ x : W, p x.val = x)
    (X Y : End ℂ V) (hY : ∀ x : W, Y x.val ∈ W) :
    compression p (X*Y) = compression p X * compression p Y := by
  apply LinearMap.ext
  intro x
  change p (X (Y x.val)) = p (X (p (Y x.val)).val)
  have h : (p (Y x.val)).val = Y x.val := congrArg Subtype.val (hp ⟨Y x.val,hY x⟩)
  rw [h]

theorem compression_scalar (hp : ∀ x : W, p x.val = x)
    (X : End ℂ V) (z : ℂ) (hX : ∀ x : W, X x.val = z • x.val) :
    compression p X = z • 1 := by
  apply LinearMap.ext
  intro x
  change p (X x.val) = z • x
  rw [hX,map_smul,hp]

theorem preserves_eigenspace {X Y : End ℂ V} (h : Y*X = X*Y) (z : ℂ)
    (x : X.eigenspace z) : Y x.val ∈ X.eigenspace z := by
  have he : X (Y x.val) = Y (X x.val) := DFunLike.congr_fun h.symm _
  rw [End.mem_eigenspace_iff,he,End.mem_eigenspace_iff.mp x.property,map_smul]

end DependentRotations.Mixing
