module
public import CommutingLifts.CollisionsAcyclicProduct

/-!
# The exact sequence of common kernels on the two sides of a cube
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Cube Cumulants.Cube.Vertex Cumulants.Cube.Box
open scoped Classical

namespace Staircase

variable {K : Type*} [CommRing K] {n s : ℕ} {X Y : Box K n}


variable {B : Box K (n+1)}

abbrev Start (X : Box K n) := X.cycles 0

def lowerCycle (B : Box K (n+1)) : Start B →ₗ[K] Start (B.side false) :=
  ((B.part false).comp (B.cycles 0).subtype).codRestrict _ fun x =>
    ⟨by change (B.side false).proj _ (B.part false x.val) = B.part false x.val
        rw [← bottom_proj,x.property.1],
     by change (B.side false).diff (B.part false x.val) = 0
        rw [← bottom,x.property.2,map_zero]⟩

theorem upper_empty (x : Start B) : B.part true x.val = 0 := by
  funext u
  change x.val (bit true u) = 0
  exact (fixed_iff _ _).mp x.property.1 _ (by rw [weight]; omega)

theorem lower_injective : Function.Injective (lowerCycle B) := by
  intro x y he
  exact Subtype.ext (B.parts (congrArg Subtype.val he)
    ((upper_empty x).trans (upper_empty y).symm))

def bring (h : B.Commutes) : Start (B.side false) →ₗ[K] Start (B.side true) :=
  (pointwise B.bridge).restrict fun x hx =>
    ⟨by rw [project_maps,hx.1],by rw [natural (B.bridge_compatible h),hx.2,map_zero]⟩

theorem initial_exact (h : B.Commutes) : Function.Exact (lowerCycle B) (bring h) := by
  intro x
  constructor
  · intro he
    have e : pointwise B.bridge x.val = 0 := congrArg Subtype.val he
    have hp : B.proj 0 (B.pair x.val 0) = B.pair x.val 0 := by
      apply B.parts
      · rw [bottom_proj,part_pair_false]
        exact x.property.1
      · rw [top_proj,part_pair_true,map_zero]
    have hd : B.diff (B.pair x.val 0) = 0 := by
      apply B.parts
      · rw [bottom,part_pair_false,x.property.2,map_zero]
      · rw [top,part_pair_false,part_pair_true,e,map_zero,map_zero,sub_zero]
    exact ⟨⟨B.pair x.val 0,hp,hd⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    change pointwise B.bridge (B.part false y.val) = 0
    simpa only [top,upper_empty,map_zero,sub_zero] using congrArg (B.part true) y.property.2

theorem initial_surjective (h : B.Commutes) (he : ExactAboveZero B) :
    Function.Surjective (bring h) := by
  intro x
  have hp : B.proj 1 (B.pair 0 x.val) = B.pair 0 x.val := by
    apply B.parts
    · rw [bottom_proj,part_pair_false,map_zero]
    · rw [top_proj,part_pair_true,sub_self]
      exact x.property.1
  have hd : B.diff (B.pair 0 x.val) = 0 := by
    apply B.parts
    · rw [bottom,part_pair_false,map_zero,map_zero]
    · rw [top,part_pair_false,part_pair_true,map_zero,x.property.2,sub_zero,map_zero]
  obtain ⟨y,hy⟩ := he 1 (by decide) _ hp hd
  obtain ⟨z,hz,ez⟩ := boundary_preimage 1 _ hp y hy
  rw [sub_self] at hz
  have hu : B.part true z = 0 := by
    funext i
    exact (fixed_iff _ _).mp hz (bit true i) (by rw [weight]; omega)
  refine ⟨⟨B.part false z,?_,?_⟩,Subtype.ext ?_⟩
  · rw [← bottom_proj,Nat.cast_zero,hz]
  · rw [← bottom,ez,part_pair_false]
  · change pointwise B.bridge (B.part false z) = x.val
    simpa only [top,hu,map_zero,sub_zero,part_pair_true] using congrArg (B.part true) ez

end Staircase

end Collisions

end
end CommutingLifts
