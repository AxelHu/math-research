module
public import CommutingLifts.CutWallsDiagram

/-!
# Short exact sequence from the two single-side expansions and the mixed expansion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CutWalls

open Finset
open scoped Classical

namespace Lift

open TensorProduct LinearMap Split Slots Diagram

variable {K U X V Y M P : Type*} [Field K]
    [AddCommGroup U] [AddCommGroup X] [AddCommGroup V] [AddCommGroup Y]
    [AddCommGroup M] [AddCommGroup P]
    [Module K U] [Module K X] [Module K V] [Module K Y] [Module K M] [Module K P]

def onLeft : Y ⊗[K] U →ₗ[K] Marks K U X V Y :=
  (LinearMap.inl K _ _).comp (TensorProduct.comm K Y U).toLinearMap

def onRight : X ⊗[K] V →ₗ[K] Marks K U X V Y :=
  LinearMap.inr K _ _

variable {ι L L' R R' A A' : Type*}
    {f : U →ₗ[K] X} {g : V →ₗ[K] Y} {a : M →ₗ[K] P}
    {d : M →ₗ[K] Marks K U X V Y} {D : P →ₗ[K] X ⊗[K] Y}

structure Tests (f : U →ₗ[K] X) (g : V →ₗ[K] Y)
    (H : Submodule K (Marks K U X V Y))
    (el : Expansion ι L L' (⊤ : Submodule K Y) (ker f))
    (er : Expansion ι R R' (⊤ : Submodule K X) (ker g))
    (em : Expansion ι A A' (range f) (range g)) : Prop where
  left : ∀ u v, onLeft (total el u v) ∈ H
  right : ∀ u v, onRight (total er u v) ∈ H
  mixed : ∀ u v, total em u v ∈ firstImage f H

variable {el : Expansion ι L L' (⊤ : Submodule K Y) (ker f)}
    {er : Expansion ι R R' (⊤ : Submodule K X) (ker g)}
    {em : Expansion ι A A' (range f) (range g)}
    (s : Square a (relation f g) d D)
    (t : Tests f g ((ker a).map d) el er em)

include s t in
theorem syzygies : (ker a).map d = ker (relation f g) := by
  apply Split.cover
  · rintro _ ⟨m, hm, rfl⟩
    rw [mem_ker, ← s.comm, show a m = 0 from hm, map_zero]
  · intro u hu y
    have h := pairs el (((ker a).map d).comap onLeft) t.left y (by trivial) u hu
    change onLeft (y ⊗ₜ[K] u) ∈ (ker a).map d at h
    simpa [onLeft] using h
  · intro v hv x
    have h := pairs er (((ker a).map d).comap onRight) t.right x (by trivial) v hv
    exact h
  · intro u v
    exact pairs em _ t.mixed (f u) ⟨u, rfl⟩ (g v) ⟨v, rfl⟩

include s t in
theorem short_exact :
    Function.Injective (inclusion a d D) ∧
    Function.Exact (inclusion a d D) (leading s) ∧
    Function.Surjective (leading s) :=
  ⟨Diagram.inject s (syzygies s t), Diagram.exact s, Diagram.onto s⟩

end Lift

end CutWalls

end
end CommutingLifts
