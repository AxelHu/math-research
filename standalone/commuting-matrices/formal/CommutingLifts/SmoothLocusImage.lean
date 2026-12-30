module

public import CommutingLifts.SmoothLocusMoves

/-!
# The image of six matrices

The kernel of (v,U) ↦ (v − XU, D U) is the graph of left
multiplication by X on the tangent space. Keeping v in W gives the
exact dimension identity used at the start of the proof in Section 8.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

local notation "Trip" => (E × E × E)

variable (X Y Z : Module.End K V)

variable (W₀ : Submodule K (Module.End K V × Module.End K V))

def tangent : Submodule K Trip := LinearMap.ker (differential X Y Z)

def accounted : Submodule K Trip :=
  motions X Y Z W₀ ⊔ (tangent X Y Z).map (left X)

theorem accounted_le (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (hW : FixedTangent X Y Z W₀) :
    accounted X Y Z W₀ ≤ tangent X Y Z := by
  refine sup_le (motions_tangent X Y Z W₀ hxy hxz hyz hW) ?_
  rintro _ ⟨U,hU,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [differential_left hxy hxz, LinearMap.mem_ker.mp hU,map_zero]

def six : (Trip × Trip) →ₗ[K] (Trip × Trip) :=
  (LinearMap.fst K _ _ - (left X).comp (LinearMap.snd K _ _)).prod
    ((differential X Y Z).comp (LinearMap.snd K _ _))

def restrictedImage : Submodule K (Trip × Trip) :=
  ((motions X Y Z W₀).prod (⊤ : Submodule K Trip)).map (six X Y Z)

theorem six_kernel :
    LinearMap.ker (six X Y Z) = (tangent X Y Z).map ((left X).prod LinearMap.id) := by
  apply le_antisymm
  · rintro ⟨v,U⟩ h
    have he : (v - left X U,differential X Y Z U) = ((0 : Trip),(0 : Trip)) :=
      LinearMap.mem_ker.mp h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact ⟨U,LinearMap.mem_ker.mpr h₂,Prod.ext (sub_eq_zero.mp h₁).symm rfl⟩
  · rintro _ ⟨U,hU,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (left X U - left X U,differential X Y Z U) = _
    rw [sub_self,LinearMap.mem_ker.mp hU]
    rfl

theorem domain_sup_kernel :
    (motions X Y Z W₀).prod (⊤ : Submodule K Trip) ⊔ LinearMap.ker (six X Y Z) =
      (accounted X Y Z W₀).prod (⊤ : Submodule K Trip) := by
  rw [six_kernel]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · exact fun _ h => ⟨(le_sup_left : motions X Y Z W₀ ≤ accounted X Y Z W₀) h.1,
        Submodule.mem_top⟩
    · rintro _ ⟨U,hU,rfl⟩
      exact ⟨(le_sup_right : (tangent X Y Z).map (left X) ≤ accounted X Y Z W₀)
        ⟨U,hU,rfl⟩,Submodule.mem_top⟩
  · rintro ⟨v,U⟩ h
    obtain ⟨w,hw,_,⟨u,hu,rfl⟩,hv⟩ := Submodule.mem_sup.mp
      (show v ∈ motions X Y Z W₀ ⊔ (tangent X Y Z).map (left X) from h.1)
    apply Submodule.mem_sup.mpr
    refine ⟨(w,U-u),⟨hw,Submodule.mem_top⟩,_,⟨u,hu,rfl⟩,Prod.ext hv ?_⟩
    exact sub_add_cancel U u

theorem image_dimension [FiniteDimensional K V] :
    finrank K (restrictedImage X Y Z W₀) + finrank K (tangent X Y Z) =
      finrank K (accounted X Y Z W₀) + 3 * finrank K E := by
  have hi : Function.Injective ((left X).prod (LinearMap.id : Trip →ₗ[K] Trip)) :=
    fun _ _ he => congrArg Prod.snd he
  have h := dim_sup_ker (six X Y Z) ((motions X Y Z W₀).prod (⊤ : Submodule K Trip))
  rw [domain_sup_kernel, six_kernel, dim_map_inj hi, dim_product, finrank_top,
    Module.finrank_prod, Module.finrank_prod] at h
  unfold restrictedImage
  omega

end
end CommutingLifts.SmoothLocus
