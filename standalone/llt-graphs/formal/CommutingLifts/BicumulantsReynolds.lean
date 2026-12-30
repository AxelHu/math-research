module
public import CommutingLifts.BicumulantsRankOne

/-!
# One group algebra element measures the multiplicity in every representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Virtual
namespace Fourier

variable {G K A : Type*} [Group G] [Fintype G] [Field K] [AddCommGroup A] [Module K A]
    (ρ : G →* Module.End K A)

variable {M : Type*} [AddCommGroup M] [Module K M] (μ : G →* Module.End K M)

def op (c : G → K) : Module.End K M :=
  ∑ g : G, c g • μ g⁻¹

def atVector (v : A) : hom ρ μ →ₗ[K] M where
  toFun f := f.val v
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def extend (φ : A →ₗ[K] K) (m : M) : hom ρ μ :=
  ⟨average ρ μ (φ.smulRight m),average_mem ρ μ _⟩

def matrixCoeff (φ : A →ₗ[K] K) (v : A) (g : G) : K :=
  (Fintype.card G : K)⁻¹ * φ (ρ g v)

theorem factor (φ : A →ₗ[K] K) (v : A) (m : M) :
    op μ (matrixCoeff ρ φ v) m = atVector ρ μ v (extend ρ μ φ m) := by
  change _ = average ρ μ (φ.smulRight m) v
  rw [op,LinearMap.sum_apply,average_apply,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => ?_)
  simp [matrixCoeff,LinearMap.smulRight_apply,mul_smul]

variable {φ : A →ₗ[K] K} {v : A} (h : average ρ ρ (φ.smulRight v) = LinearMap.id)

include h in
theorem recovers (f : hom ρ μ) : extend ρ μ φ (atVector ρ μ v f) = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change average ρ μ (φ.smulRight (f.val v)) x = f.val x
  have he := congrArg f.val (DFunLike.congr_fun h x)
  rw [average_apply,LinearMap.id_apply,map_smul,map_sum] at he
  rw [← he,average_apply]
  simp only [LinearMap.smulRight_apply,map_smul,f.property _ _]

include h in
theorem projector :
    op μ (matrixCoeff ρ φ v) * op μ (matrixCoeff ρ φ v) = op μ (matrixCoeff ρ φ v) := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,factor,factor,recovers ρ μ h]

include h in
theorem realization :
    (finrank K (op μ (matrixCoeff ρ φ v)).range : ℤ) = pairing ρ μ := by
  have he : (op μ (matrixCoeff ρ φ v)).range = (atVector ρ μ v).range := by
    apply le_antisymm
    · rintro _ ⟨m,rfl⟩
      exact ⟨_,(factor ρ μ φ v m).symm⟩
    · rintro _ ⟨f,rfl⟩
      exact ⟨atVector ρ μ v f,by rw [factor,recovers ρ μ h]⟩
  rw [he,LinearMap.finrank_range_of_inj
    (Function.LeftInverse.injective (recovers ρ μ h))]
  rfl

end Fourier

end Bicumulants

end
end CommutingLifts
