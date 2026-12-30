module
public import CommutingLifts.CumulantsSplitting
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Extension of finite coordinate presentations from integer matrices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Integral
open LinearMap TensorProduct
open scoped Classical
variable (K : Type*) [CommRing K] (I J : Type*) [Fintype I] [Fintype J]

def coordinates : (K ⊗[ℤ] (I → ℤ)) ≃ₗ[K] (I → K) :=
  (TensorProduct.piRight ℤ K K (fun _ : I => ℤ)).trans
    (LinearEquiv.piCongrRight fun _ => AlgebraTensorModule.rid ℤ K K)

theorem coordinates_tmul (a : K) (x : I → ℤ) :
    coordinates K I (a ⊗ₜ[ℤ] x) = a • fun i => (x i : K) := by
  funext i
  change AlgebraTensorModule.rid ℤ K K (a ⊗ₜ[ℤ] x i) = a * (x i : K)
  rw [AlgebraTensorModule.rid_tmul,zsmul_eq_mul,mul_comm]

variable {I J K}

theorem coordinates_natural (f : (I → ℤ) →ₗ[ℤ] (J → ℤ)) (g : (I → K) →ₗ[K] (J → K))
    (h : ∀ x, (fun j => (f x j : K)) = g (fun i => (x i : K))) (v : K ⊗[ℤ] (I → ℤ)) :
    coordinates K J (f.baseChange K v) = g (coordinates K I v) := by
  have he : (coordinates K J).toLinearMap.comp (f.baseChange K) =
      g.comp (coordinates K I).toLinearMap := by
    apply AlgebraTensorModule.ext
    intro a x
    rw [comp_apply,comp_apply,baseChange_tmul,LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap,coordinates_tmul,coordinates_tmul,h,map_smul]
  exact LinearMap.congr_fun he v

theorem coordinates_quotient (f : (I → ℤ) →ₗ[ℤ] (J → ℤ)) (g : (I → K) →ₗ[K] (J → K))
    (h : ∀ x, (fun j => (f x j : K)) = g (fun i => (x i : K))) :
    ∃ e : ((K ⊗[ℤ] (J → ℤ)) ⧸ (f.baseChange K).range) ≃ₗ[K] (J → K) ⧸ g.range,
      ∀ v, e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (coordinates K J v) := by
  have hm : (f.baseChange K).range.map (coordinates K J).toLinearMap = g.range := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,(coordinates_natural f g h x).symm⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := (coordinates K I).surjective z
      exact ⟨_,⟨x,rfl⟩,coordinates_natural f g h x⟩
  exact ⟨Submodule.Quotient.equiv _ _ (coordinates K J) hm,fun _ => rfl⟩

end Integral

end Cumulants

end
end CommutingLifts
