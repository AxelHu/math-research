module
public import CommutingLifts.CollisionsScore

/-!
# Schur additivity in a short exact sequence of permutation-group modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Virtual Cumulants.Alternant Module Equiv Finset
open scoped Classical
namespace Types

variable {V K A B M Z : Type*} [Fintype V] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M] [AddCommGroup Z] [Module K Z]
    [Module.Finite K A] [Module.Finite K B] [Module.Finite K M] [Module.Finite K Z]
    {ρ : Perm V →* Module.End K A} {τ : Perm V →* Module.End K B}
    {μ : Perm V →* Module.End K M} {ζ : Perm V →* Module.End K Z}
    {n : ℕ} {a : Fin n → ℕ}


theorem score_exact [CharZero K] {i : A →ₗ[K] B} {p : B →ₗ[K] M}
    (hi : i ∈ hom ρ τ) (hp : p ∈ hom τ μ) (inj : Function.Injective i)
    (mid : Function.Exact i p) (sur : Function.Surjective p) (ha : Antitone a) :
    score ρ a = score τ a - score μ a := by
  obtain ⟨j,hj,e⟩ := splitting hp
  have h (y : M) : p (j y) = y := by
    obtain ⟨x,rfl⟩ := sur y
    exact e x
  let S := Virtual.Split.mk p j hp hj h
  let f : A →ₗ[K] S.p.ker := i.codRestrict _ fun x => (mid _).mpr ⟨x,rfl⟩
  have hf : f ∈ hom ρ S.rest := fun g x => Subtype.ext (hi g x)
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ eq => inj (congrArg Subtype.val eq),?_⟩
    intro y
    obtain ⟨x,hx⟩ := (mid _).mp y.property
    exact ⟨x,Subtype.ext hx⟩
  rw [equivalent hf hb ha,split_score S]
  omega

end Types

end Collisions

end
end CommutingLifts
