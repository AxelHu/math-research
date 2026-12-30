module
public import CommutingLifts.CollisionsForestFinish

/-!
# Extending prescribed identifications of the separated representation, including repeated types
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u

namespace Labelled
open Split Regular Motion Bridge Virtual Types

variable {U I : Type u} [Fintype U] [LinearOrder I] {A B D : Labelled I}
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {ρ : Perm U →* Module.End K W} {s n m : ℕ}
attribute [local instance high] regionEq


/-- A common model of just the separated representation. In particular
there is no identification of the surrounding permutation spaces. -/
structure Placement (A : Labelled I) (ρ : Perm U →* Module.End K W) where
  e : U ≃ A.V
  iso : Types.Iso ρ (Types.change e (Regular.fiber A.fresh (separate_inj A.base) ⊥ (A.sample K) 0))

namespace Placement
variable (P : A.Placement ρ) (Q : B.Placement ρ)

abbrev read (x : W) : Std A.V → K := (P.iso.fwd x).val

def level (d : Edge I) (j : ℕ) : Submodule K W :=
  (A.filtration K d j).comap ((A.origin K).subtype.comp P.iso.fwd)

omit [Fintype U] [LinearOrder I] in
theorem within (x : W) : P.read x ∈ A.origin K := (P.iso.fwd x).property

omit [Fintype U] [LinearOrder I] in
theorem covers {v} (hv : v ∈ A.origin K) : ∃ x, P.read x = v := by
  obtain ⟨x,hx⟩ := P.iso.bijective.2 ⟨v,hv⟩
  exact ⟨x,congrArg Subtype.val hx⟩

omit [Fintype U] in
theorem inside [CharZero K] (d : Edge I) (j : ℕ) :
    A.filtration K d j ≤ A.origin K := by
  rw [filtration,flag_at _ _ (separate_inj A.base) A.onto _
    (generic_point _ (A.injective_sample K) _)]
  exact levels_bot _ _ (separate_inj A.base) _ _ _

abbrev ambientAct := Types.change P.e (Regular.representation A.V K)

omit [Fintype U] [LinearOrder I] in
theorem embeds :
    (A.origin K).subtype.comp P.iso.fwd ∈ hom ρ P.ambientAct :=
  comp_mem (change_hom P.e (Regular.inclusion
    (stable A.fresh (separate_inj A.base) ⊥ (A.sample K) 0))) P.iso.ht

variable [CharZero K]

omit [LinearOrder I] in
theorem complete :
    ∃ E : Types.Iso P.ambientAct Q.ambientAct, ∀ x, E.fwd (P.read x) = Q.read x := by
  have hw : Module.Finite K W :=
    Module.Finite.of_injective P.iso.fwd P.iso.bijective.1
  obtain ⟨S,hS⟩ := Types.retract P.embeds
    ((Submodule.subtype_injective _).comp P.iso.bijective.1)
  obtain ⟨T,hT⟩ := Types.retract Q.embeds
    ((Submodule.subtype_injective _).comp Q.iso.bijective.1)
  have hr (a : Fin (Fintype.card U) → ℕ) (ha : Antitone a) :
      Types.score S.rest a = Types.score T.rest a := by
    have h : Types.score P.ambientAct a = Types.score Q.ambientAct a := by
      rw [ambientAct,ambientAct,change_score,change_score,
        score_regular (P.e.symm.trans Q.e) K ha,change_score]
    rw [split_score S,split_score T] at h
    exact add_left_cancel h
  obtain ⟨F⟩ := Types.classify _ _ le_rfl hr
  refine ⟨Types.Iso.join S T (Types.Iso.refl ρ) F, fun x => ?_⟩
  have ht := Types.Iso.join_i S T (Types.Iso.refl ρ) F x
  rw [hS,hT] at ht
  exact ht

end Placement
end Labelled

end Collisions

end
end CommutingLifts
