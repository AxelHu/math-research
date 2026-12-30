module
public import CommutingLifts.CollisionsInitial
public import CommutingLifts.CollisionsScoreExact

/-!
# The common kernel as an actual representation of the symmetric group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Cube Cumulants.Cube.Vertex Cumulants.Cube.Box
open Equiv Module
open scoped Classical

namespace Staircase

variable {K V : Type*} [Field K] {n m : ℕ} {X : Box K n} {B : Box K (n+1)}


structure Action (V : Type*) (X : Box K n) where
  atV : ∀ u, Perm V →* Module.End K (X.V u)
  intertwines : ∀ g, Compatible (X := X) (Y := X) (fun u => atV u g)
  finite : ∀ u, Module.Finite K (X.V u)

namespace Action

def side (A : Action V B) (b : Bool) : Action V (B.side b) where
  atV u := A.atV (bit b u)
  intertwines g := fun e x => A.intertwines g (.later b e) x
  finite u := A.finite (bit b u)

/-- Restrict the diagonal action to the joint kernel of the outgoing
maps at the all-zero vertex. -/
def start (A : Action V X) : Perm V →* Module.End K (Start X) where
  toFun g := cycleMap 0 (A.intertwines g)
  map_one' := by
    apply LinearMap.ext
    intro x
    refine Subtype.ext (funext fun u => ?_)
    change A.atV u 1 (x.val u) = x.val u
    rw [map_one,one_apply_eq_self]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    refine Subtype.ext (funext fun u => ?_)
    change A.atV u (g*h) (x.val u) = A.atV u g (A.atV u h (x.val u))
    rw [map_mul,mul_apply_eq_comp]

theorem start_finite (A : Action V X) : Module.Finite K (Start X) := by
  let := Fintype.ofFinite (Vertex n)
  let := A.finite
  unfold Start
  infer_instance

theorem lower (A : Action V B) : lowerCycle B ∈ Virtual.hom A.start (A.side false).start :=
  fun _ _ => rfl

theorem across (A : Action V B) (hs : B.Commutes) :
    bring hs ∈ Virtual.hom (A.side false).start (A.side true).start := by
  intro g x
  exact Subtype.ext (funext fun u => A.intertwines g (.head u) (x.val u))

def read (X : Box K 0) : Start X →ₗ[K] X.V nil :=
  (LinearMap.proj nil).comp (X.cycles 0).subtype

theorem read_bijective (X : Box K 0) : Function.Bijective (read X) := by
  constructor
  · intro x y h
    refine Subtype.ext (funext fun u => ?_)
    cases u
    exact h
  · intro v
    let x : X.All := fun u => by cases u; exact v
    have hp : X.proj 0 x = x := by
      funext u
      cases u
      simp [proj,weight]
    exact ⟨⟨x,hp,rfl⟩,rfl⟩

theorem read_hom {X : Box K 0} (A : Action V X) : read X ∈ Virtual.hom A.start (A.atV nil) :=
  fun _ _ => rfl

end Action
end Staircase

end Collisions

end
end CommutingLifts
