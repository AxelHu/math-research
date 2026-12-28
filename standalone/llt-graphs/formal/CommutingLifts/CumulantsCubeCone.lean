module
public import CommutingLifts.CumulantsCubeClasses

/-!
# Eliminating a surjective direction by explicit lifts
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

/-- An exact first direction together with a specified diagram of kernels. -/
structure Kernels (X : Box K n) (B : Box K (n+1)) where
  square : B.Commutes
  j : X.Family (B.side false)
  chain : Compatible j
  inject : ∀ i, Function.Injective (j i)
  mid : ∀ i, Function.Exact (j i) (B.bridge i)
  onto : ∀ i, Function.Surjective (B.bridge i)

namespace Kernels
variable (r : Kernels X B)

def embed : X.All →ₗ[K] B.All where
  toFun x := B.pair (pointwise r.j x) 0
  map_add' x y := by apply B.parts <;> simp
  map_smul' a x := by apply B.parts <;> simp

theorem core (x : X.All) : B.part false (r.embed x) = pointwise r.j x := rfl
theorem rest (x : X.All) : B.part true (r.embed x) = 0 := rfl

theorem respects (x : X.All) : B.diff (r.embed x) = r.embed (X.diff x) := by
  apply B.parts
  · rw [bottom,r.core,natural r.chain,r.core]
  · rw [top,r.core,r.rest,r.rest,map_zero,sub_zero]
    exact (point_exact r.mid _).mpr ⟨x,rfl⟩

theorem degree (p : ℤ) (x : X.All) : B.proj p (r.embed x) = r.embed (X.proj p x) := by
  apply B.parts
  · rw [bottom_proj,r.core,project_maps,r.core]
  · rw [top_proj,r.rest,r.rest,map_zero]

theorem inj : Function.Injective r.embed := by
  intro x y h
  exact point_inj r.inject (congrArg (B.part false) h)

/-- Any cycle in the cone can be moved into the kernel layer. -/
theorem reduce (x : B.All) (hx : B.diff x = 0) :
    ∃ y u, X.diff y = 0 ∧ x = r.embed y + B.diff u := by
  obtain ⟨z,hz⟩ := point_surj r.onto (B.part true x)
  let u := B.pair z 0
  let v := x - B.diff u
  have dv : B.diff v = 0 := by unfold v; rw [map_sub,hx,square_zero r.square,sub_zero]
  have hv : B.part true v = 0 := by
    unfold v u
    rw [map_sub,top,part_pair_false,part_pair_true,map_zero,sub_zero,hz,sub_self]
  have hf : pointwise B.bridge (B.part false v) = 0 := by
    simpa only [top,hv,map_zero,sub_zero] using congrArg (B.part true) dv
  obtain ⟨y,hy⟩ := (point_exact r.mid _).mp hf
  have he : r.embed y = v := B.parts ((r.core y).trans hy) ((r.rest y).trans hv.symm)
  refine ⟨y,u,r.inj ?_,?_⟩
  · rw [← r.respects,he,dv,map_zero]
  · rw [he,sub_add_cancel]

/-- A coboundary supported on the kernel layer is a coboundary there. -/
theorem reflect (x : X.All) (u : B.All) (hu : B.diff u = r.embed x) :
    ∃ y, X.diff y = x := by
  obtain ⟨z,hz⟩ := point_surj r.onto (B.part true u)
  have hf : pointwise B.bridge (B.part false u - (B.side false).diff z) = 0 := by
    rw [map_sub,← natural (B.bridge_compatible r.square),hz,← top,hu,r.rest]
  obtain ⟨y,hy⟩ := (point_exact r.mid _).mp hf
  refine ⟨y,point_inj r.inject ?_⟩
  rw [← natural r.chain,hy,map_sub,square_zero (side_commutes r.square false),sub_zero,
    ← bottom,hu,r.core]

end Kernels
end Box
end Cube

end Cumulants

end
end CommutingLifts
