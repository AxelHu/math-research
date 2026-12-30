module
public import CommutingLifts.MatroidTestsCycles

/-!
# A one-sided inequality for Schur multiplicity in a left exact sequence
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

variable {D E F : Type*} [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {ρ : Perm V →* Module.End K D}
    {τ : Perm V →* Module.End K E} {μ : Perm V →* Module.End K F}
    {i : D →ₗ[K] E} {p : E →ₗ[K] F}

def onImage (hp : p ∈ Virtual.hom τ μ) : Perm V →* Module.End K p.range where
  toFun g := (μ g).restrict (by
    rintro _ ⟨v,rfl⟩
    exact ⟨τ g v, hp g v⟩)
  map_one' := by
    ext1 x
    exact Subtype.ext (show μ 1 x.val = x.val by rw [map_one,one_apply_eq_self])
  map_mul' g h := by
    ext1 x
    exact Subtype.ext (show μ (g*h) x.val = μ g (μ h x.val) by rw [map_mul,mul_apply_eq_comp])

/-- The inequality holds with no surjectivity at the right end. -/
theorem short_bound [Fintype V] [CharZero K]
    [Module.Finite K D] [Module.Finite K E] [Module.Finite K F]
    (hi : i ∈ Virtual.hom ρ τ) (hp : p ∈ Virtual.hom τ μ)
    (inj : Function.Injective i) (mid : Function.Exact i p)
    {a : Fin m → ℕ} (ha : Antitone a) :
    Types.score τ a - Types.score μ a ≤ Types.score ρ a := by
  have r : p.rangeRestrict ∈ Virtual.hom τ (onImage hp) := fun g x => Subtype.ext (hp g x)
  have h : Function.Exact i p.rangeRestrict := by
    intro y
    rw [← mid]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  have hq : p.range.subtype ∈ Virtual.hom (onImage hp) μ := fun _ _ => rfl
  rw [Types.score_exact hi r inj h (by rintro ⟨_,y,rfl⟩; exact ⟨y,rfl⟩) ha]
  have := Types.embedding hq p.range.subtype_injective ha
  omega

end Band

end MatroidTests

end
end CommutingLifts
