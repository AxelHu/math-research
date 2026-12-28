module
public import CommutingLifts.CumulantsCubeDiff

/-!
# The signed differential and the actual homogeneous layers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cube
open Vertex
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

namespace Box
variable {X Y : Box K n} {B D : Box K (n+1)}

variable (X)
def proj (p : ℤ) : X.All →ₗ[K] X.All where
  toFun x u := if (weight u : ℤ) = p then x u else 0
  map_add' v w := by
    funext u
    rw [Pi.add_apply, Pi.add_apply]
    split <;> simp
  map_smul' r v := by
    funext u
    rw [Pi.smul_apply,Pi.smul_apply]
    split <;> simp

variable {X}
theorem fixed_iff (p : ℤ) (x : X.All) :
    X.proj p x = x ↔ ∀ u, (weight u : ℤ) ≠ p → x u = 0 := by
  constructor
  · intro h u hu
    have he : (if (weight u : ℤ) = p then x u else 0) = x u := congrFun h u
    rwa [ite_eq_right hu,eq_comm] at he
  · intro h
    funext u
    simp only [proj,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rfl
    · exact (h u ‹_›).symm

theorem project_twice (p : ℤ) (x : X.All) : X.proj p (X.proj p x) = X.proj p x :=
  (fixed_iff _ _).mpr fun _ h => ite_eq_right h

theorem project_maps (f : X.Family Y) (p : ℤ) (x : X.All) :
    Y.proj p (pointwise f x) = pointwise f (X.proj p x) := by
  funext u
  change (if (weight u : ℤ) = p then f u (x u) else 0) =
    f u (if (weight u : ℤ) = p then x u else 0)
  split <;> simp

theorem bottom_proj (p : ℤ) (x : B.All) :
    B.part false (B.proj p x) = (B.side false).proj p (B.part false x) := rfl

theorem top_proj (p : ℤ) (x : B.All) :
    B.part true (B.proj p x) = (B.side true).proj (p-1) (B.part true x) := by
  funext u
  have h : (weight (bit true u) : ℤ) = p ↔ (weight u : ℤ) = p-1 := by
    rw [weight]
    omega
  exact if_congr h rfl rfl

/-- Projection to a single layer commutes with the differential
after increasing the target degree by one. -/
theorem shifts (p : ℤ) (x : X.All) :
    X.proj (p+1) (X.diff x) = X.diff (X.proj p x) := by
  induction n generalizing p with
  | zero => rw [diff,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  | succ n ih =>
    apply X.parts
    · rw [bottom_proj,bottom,ih,bottom,bottom_proj]
    · rw [top_proj,top,map_sub,add_sub_cancel_right,project_maps,top,top_proj,bottom_proj]
      have he := ih (X := X.side true) (p-1) (X.part true x)
      rw [sub_add_cancel] at he
      rw [he]

theorem boundary (p : ℤ) (x : X.All) (h : X.proj p x = x) :
    X.proj (p+1) (X.diff x) = X.diff x := by rw [shifts,h]

theorem boundary_preimage (p : ℤ) (x : X.All) (h : X.proj p x = x) (u : X.All)
    (hu : X.diff u = x) : ∃ v, X.proj (p-1) v = v ∧ X.diff v = x := by
  exact ⟨_,project_twice (p-1) u,by rw [← shifts,sub_add_cancel,hu,h]⟩

end Box
end Cube

end Cumulants

end
end CommutingLifts
