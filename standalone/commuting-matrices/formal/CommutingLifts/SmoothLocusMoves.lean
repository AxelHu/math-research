module

public import CommutingLifts.SmoothLocusDifferential

/-!
# Allowed motions and their end images

W₀ consists of variations of Y and Z at fixed X. The space W also
allows a simultaneous change of basis. At the two ends the changes
of basis are independent. This defines the space B of (8.1).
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

/-- Put a pair of variations in the last two coordinates. -/
def fixedFirst (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (End K V × End K V) →ₗ[K] (End K V × End K V × End K V) :=
  (0 : _ →ₗ[K] End K V).prod LinearMap.id

def motions : Submodule K Trip :=
  W₀.map (fixedFirst K V) ⊔ LinearMap.range (orbit X Y Z)

theorem mem_motions {v : Trip} :
    v ∈ motions X Y Z W₀ ↔ ∃ u ∈ W₀, ∃ S : E,
      (ad X S, u.1 + ad Y S, u.2 + ad Z S) = v := by
  rw [motions,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨S,rfl⟩,rfl⟩
    refine ⟨u,hu,S,?_⟩
    change _ = ((0 : E) + ad X S, u.1 + ad Y S, u.2 + ad Z S)
    rw [zero_add]
  · rintro ⟨u,hu,S,rfl⟩
    refine ⟨_,⟨u,hu,rfl⟩,_,⟨S,rfl⟩,?_⟩
    change ((0 : E) + ad X S, u.1 + ad Y S, u.2 + ad Z S) = _
    rw [zero_add]

/-- These linear equations mean that both variations commute with X
and that their variation of [Y,Z] vanishes. -/
def FixedTangent : Prop :=
  ∀ u ∈ W₀, ad X u.1 = 0 ∧ ad X u.2 = 0 ∧ ad Z u.1 = ad Y u.2

theorem motions_tangent (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (hW : FixedTangent X Y Z W₀) :
    motions X Y Z W₀ ≤ LinearMap.ker (differential X Y Z) := by
  refine sup_le ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (ad Z u.1 - ad Y u.2, ad X u.2 - ad Z 0, ad Y 0 - ad X u.1) = _
    obtain ⟨h₁,h₂,h₃⟩ := hW u hu
    rw [h₁,h₂,h₃,map_zero,map_zero,sub_self,sub_self]
    rfl
  · rintro _ ⟨S,rfl⟩
    exact LinearMap.mem_ker.mpr (orbit_tangent hxy hxz hyz S)

abbrev EndPairs (X : E) :=
  (End K (Cok X) × End K (Cok X)) × (End K (Null X) × End K (Null X))

def bothEnds : (E × E) →ₗ[K] EndPairs X :=
  ((plus X).prodMap (plus X)).prod ((minus X).prodMap (minus X))

def endOrbit : (End K (Cok X) × End K (Null X)) →ₗ[K] EndPairs X :=
  ((ad (plus X Y)).prod (ad (plus X Z))).prodMap
    ((ad (minus X Y)).prod (ad (minus X Z)))

def endMotions : Submodule K (EndPairs X) :=
  W₀.map (bothEnds X) ⊔ LinearMap.range (endOrbit X Y Z)

theorem ends_mem (u : E × E) (hu : u ∈ W₀)
    (P : End K (Cok X)) (M : End K (Null X)) :
    ((plus X u.1 + ad (plus X Y) P, plus X u.2 + ad (plus X Z) P),
      (minus X u.1 + ad (minus X Y) M, minus X u.2 + ad (minus X Z) M)) ∈
      endMotions X Y Z W₀ :=
  Submodule.mem_sup.mpr ⟨_,⟨u,hu,rfl⟩,_,⟨(P,M),rfl⟩,rfl⟩

end
end CommutingLifts.SmoothLocus
