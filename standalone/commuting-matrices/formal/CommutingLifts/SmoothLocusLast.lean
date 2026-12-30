module

public import CommutingLifts.SmoothLocusRecords

/-!
# The last unrecorded matrix

If all the preceding records are zero, only b₁ can remain. The
differential applied to a gives Xb₁ = 0. The Bianchi identity then
gives b₁X = 0 as well, over a field of arbitrary characteristic.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

local notation "Trip" => (E × E × E)

variable (X Y Z : Module.End K V)
local notation "Six" => (Trip × Trip)
local notation "Pairs" => ((E × E) × (E × E))

variable (W₀ : Submodule K (Module.End K V × Module.End K V))

def lastSlot (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    End K V →ₗ[K]
      ((End K V × End K V × End K V) × (End K V × End K V × End K V)) :=
  (0 : End K V →ₗ[K] (End K V × End K V × End K V)).prod
    (LinearMap.id.prod (0 : End K V →ₗ[K] (End K V × End K V)))

theorem only_last {z : Six} (hz : z ∈ firstCut X Y Z W₀)
    (h : linkedPairs K V z = 0) : lastSlot K V z.2.1 = z := by
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := z
  have ha : a = 0 := LinearMap.mem_ker.mp hz.2
  change ((b,b+f),(c,c-e)) = ((0,0),(0,0)) at h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  obtain ⟨hb,hf⟩ := Prod.mk.inj hx
  obtain ⟨hc,he⟩ := Prod.mk.inj hy
  rw [hb,zero_add] at hf
  rw [hc,zero_sub,neg_eq_zero] at he
  rw [ha,hb,hc,he,hf]
  rfl

theorem last_transfer (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (hW : FixedTangent X Y Z W₀) (D : E)
    (hD : lastSlot K V D ∈ restrictedImage X Y Z W₀) :
    D ∈ LinearMap.ker (transfer X) := by
  obtain ⟨⟨v,U⟩,hv,he⟩ := hD
  change (v - left X U,differential X Y Z U) = ((0 : Trip),D,0,0) at he
  obtain ⟨hvU,hb⟩ := Prod.mk.inj he
  have ht := LinearMap.mem_ker.mp (motions_tangent X Y Z W₀ hxy hxz hyz hW
    (show v ∈ motions X Y Z W₀ from hv.1))
  rw [sub_eq_zero.mp hvU,differential_left hxy hxz,hb] at ht
  have hl : X * D = 0 := congrArg Prod.fst ht
  have hi := bianchi hxy hxz hyz U
  change ad X (differential X Y Z U).1 + ad Y (differential X Y Z U).2.1 +
    ad Z (differential X Y Z U).2.2 = 0 at hi
  rw [hb] at hi
  change ad X D + ad Y 0 + ad Z 0 = 0 at hi
  rw [map_zero,map_zero,add_zero,add_zero,ad_apply,hl,sub_zero] at hi
  exact LinearMap.mem_ker.mpr (Prod.ext hl hi)

theorem last_kernel (hxy : X * Y = Y * X) (hxz : X * Z = Z * X)
    (hyz : Y * Z = Z * Y) (hW : FixedTangent X Y Z W₀) :
    firstCut X Y Z W₀ ⊓ LinearMap.ker (linkedPairs K V) ≤
      (LinearMap.ker (transfer X)).map (lastSlot K V) := by
  intro z hz
  have he := only_last X Y Z W₀ hz.1 (LinearMap.mem_ker.mp hz.2)
  refine ⟨z.2.1,last_transfer X Y Z W₀ hxy hxz hyz hW _ ?_,he⟩
  rw [he]
  exact hz.1.1

end
end CommutingLifts.SmoothLocus
