module
public import CommutingLifts.CollisionsMixedScore

/-!
# A group action on any collection of vertices of a cube
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Equiv Cube Cube.Vertex Cube.Box Collisions Collisions.Staircase

namespace Band

variable {n m : ℕ} {K V : Type*} [Field K] {X : Box K n}

def space (X : Box K n) (S : Finset (Vertex n)) : Submodule K X.All where
  carrier := {x | ∀ u, u ∉ S → x u = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy u hu => by rw [Pi.add_apply,hx u hu,hy u hu,add_zero]
  smul_mem' := fun _ _ hx u hu => by rw [Pi.smul_apply,hx u hu,smul_zero]

variable (A : Action V X) (S : Finset (Vertex n))

def rep : Perm V →* Module.End K (space X S) where
  toFun g := (pointwise (X := X) (Y := X) (fun u => A.atV u g)).restrict
    fun x hx u hu => show A.atV u g (x u) = 0 by rw [hx u hu,map_zero]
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

include A in
theorem finite : Module.Finite K (space X S) := by
  let := Fintype.ofFinite (Vertex n)
  let := A.finite
  infer_instance

variable (X) (u : Vertex n)

def embed : space X S →ₗ[K] space X (insert u S) :=
  Submodule.inclusion fun _ h v hv => h v (fun e => hv (mem_insert_of_mem e))

def evaluate : space X (insert u S) →ₗ[K] X.V u :=
  (LinearMap.proj u).comp (space X (insert u S)).subtype

theorem short (hu : u ∉ S) : Function.Exact (embed X S u) (evaluate X S u) := by
  intro x
  constructor
  · intro he
    refine ⟨⟨x.val,?_⟩,rfl⟩
    intro v hv
    by_cases h : v = u
    · subst v
      exact he
    exact x.prop v (fun e => (mem_insert.mp e).elim h hv)
  · rintro ⟨y,rfl⟩
    exact y.prop u hu

theorem onto : Function.Surjective (evaluate X S u) := by
  intro y
  refine ⟨⟨Pi.single u y,?_⟩,Pi.single_eq_same u y⟩
  intro v hv
  exact Pi.single_eq_of_ne (show v ≠ u from fun e => hv (mem_insert.mpr (.inl e))) _

end Band

end MatroidTests

end
end CommutingLifts
