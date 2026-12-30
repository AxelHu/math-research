module
public import CommutingLifts.MatroidTestsMeasure

/-!
# The homogeneous cycles and the next differential as representations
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

def level (n p : ℕ) : Finset (Vertex n) :=
  let _ := Fintype.ofFinite (Vertex n)
  univ.filter (fun u => weight u = p)

theorem member {u : Vertex n} {p : ℕ} : u ∈ level n p ↔ weight u = p := by
  let _ := Fintype.ofFinite (Vertex n)
  exact (mem_filter.trans (and_iff_right (mem_univ u)))

abbrev layer (X : Box K n) (p : ℕ) := space X (level n p)

theorem fixed (p : ℕ) (x : X.All) : x ∈ layer X p ↔ X.proj p x = x := by
  rw [fixed_iff]
  change (∀ u, u ∉ level n p → x u = 0) ↔ _
  simp only [member,ne_eq,Int.ofNat_inj]

def close (A : Action V X) (p : ℕ) : Perm V →* Module.End K (X.cycles p) where
  toFun g := cycleMap p (A.intertwines g)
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

theorem finite_close (A : Action V X) (p : ℕ) : Module.Finite K (X.cycles p) := by
  let := Fintype.ofFinite (Vertex n)
  let := A.finite
  infer_instance

variable (X) (p : ℕ)

def entry : X.cycles p →ₗ[K] layer X p :=
  Submodule.inclusion fun _ h => (fixed _ _).mpr h.1

def step (hs : X.Commutes) : layer X p →ₗ[K] X.cycles (p+1) :=
  X.diff.restrict fun x hx =>
    ⟨by rw [Nat.cast_add,Nat.cast_one]; exact boundary p x ((fixed p x).mp hx), square_zero hs x⟩

variable (hs : X.Commutes)

theorem mid : Function.Exact (entry X p) (step X p hs) := by
  intro x
  constructor
  · intro h
    exact ⟨⟨x.val,(fixed p x.val).mp x.prop,congrArg Subtype.val h⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext y.prop.2

theorem covers (h : ∀ x, X.proj (p+1 : ℕ) x = x → X.diff x = 0 → ∃ y, X.diff y = x) :
    Function.Surjective (step X p hs) := by
  intro x
  obtain ⟨y,hy⟩ := h _ x.prop.1 x.prop.2
  obtain ⟨z,hz,dz⟩ := boundary_preimage _ _ x.prop.1 y hy
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hz
  exact ⟨⟨z,(fixed _ _).mpr hz⟩,Subtype.ext dz⟩

variable {X} (A : Action V X)

theorem entry_map : entry X p ∈ Virtual.hom (close A p) (rep A (level n p)) := fun _ _ => rfl

theorem step_map :
    step X p hs ∈ Virtual.hom (rep A (level n p)) (close A (p+1)) := by
  intro g x
  exact Subtype.ext (natural (A.intertwines g) x.val)

end Band

end MatroidTests

end
end CommutingLifts
