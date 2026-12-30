module
public import CommutingLifts.CollisionsPlacementExtension
public import CommutingLifts.CollisionsLabelCumulant

/-!
# Ordinary and connected comparisons in any common representation, with the exact kernel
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

namespace Placement
variable (P : A.Placement ρ) (Q : B.Placement ρ) (R : D.Placement ρ)


open Cumulative Polynomial Alternant
variable [CharZero K] (c : I → Clr s) (π : Part s)

include P Q in
omit [LinearOrder I] [CharZero K] [Fintype U] in
theorem same_size : Fintype.card A.V = Fintype.card B.V :=
  Fintype.card_congr (P.e.symm.trans Q.e)

/-- All that must be compared are the actual subspaces in W. -/
theorem compare (h : ∀ d, joins c π d → ∀ j, P.level d j ≤ Q.level d j) (m : ℕ) :
    Difference (Fintype.card A.V) 1
      (character (A.setting c) π m) (character (B.setting c) π m) := by
  let F := P.extend Q
  exact CarriesAt.compare P.e Q.e F.acts F.left F.right
    (F.atBlocks c π h) F.symm.ground m

theorem recover (h : ∀ d, joins c π d → ∀ j, P.level d j = Q.level d j) (m : ℕ) :
    character (A.setting c) π m = character (B.setting c) π m := by
  let F := P.extend Q
  exact CarriesAt.equal P.e Q.e F.acts F.left F.right
    (F.atBlocks c π (fun d t j => (h d t j).le))
    (F.symm.atBlocks c π (fun d t j => (h d t j).ge)) m

variable (h : ∀ d j, P.level d j ≤ Q.level d j) (k : ℕ)

abbrev arrow := (P.extend Q).flow h
def remove := (P.arrow Q h).top c k
abbrev rep := Types.change P.e ((A.setting c).rep k K)

theorem equiv : P.remove Q c h k ∈ Virtual.hom (P.rep c k) (Q.rep c k) :=
  fun σ => (P.arrow Q h).equivariant c k _ _ ((P.extend Q).acts σ)

def kernel : Perm U →* Module.End K (LinearMap.ker (P.remove Q c h k)) :=
  Virtual.restrict (P.rep c k) _ (by
    intro g x hx
    rw [LinearMap.mem_ker,P.equiv Q c h k g x,LinearMap.mem_ker.mp hx,map_zero])

variable (hf : ∀ d : Bridge.Edge I, c d.val.1 = c d.val.2 → ∀ j, Q.level d j ≤ P.level d j)
include hf in
theorem onto : Function.Surjective (P.remove Q c h k) :=
  (P.arrow Q h).surjective c ((P.extend Q).symm.atBlocks c ⊥ hf) (P.extend Q).right k

include hf in
theorem coefficient {a : Fin m → ℕ} (ha : Antitone a) :
    (schurCoeff a ((A.setting c).cumulant m - (B.setting c).cumulant m)).coeff k =
      Types.score (P.kernel Q c h k) a := by
  rw [Cumulative.sub_coeff,Polynomial.coeff_sub,Motion.score_cumulant _ K a ha,
    Motion.score_cumulant _ K a ha,← change_score P.e,← change_score Q.e ((B.setting c).rep k K)]
  have : Module.Finite K ((A.setting c).RSpace k K) :=
    ((A.setting c).LLT_product K).choose_spec.1 k
  have : Module.Finite K ((B.setting c).RSpace k K) :=
    ((B.setting c).LLT_product K).choose_spec.1 k
  have hi : (LinearMap.ker (P.remove Q c h k)).subtype ∈
      Virtual.hom (P.kernel Q c h k) (P.rep c k) := fun _ _ => rfl
  have ex : Function.Exact (LinearMap.ker (P.remove Q c h k)).subtype (P.remove Q c h k) := by
    intro x
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,fun ⟨w,hw⟩ => hw ▸ w.property⟩
  exact (Types.score_exact hi (P.equiv Q c h k) (Submodule.subtype_injective _)
    ex (P.onto Q c h k hf) ha).symm

include h hf in
theorem cumulant (m : ℕ) :
    Positive (Fintype.card A.V) 0 ((A.setting c).cumulant m - (B.setting c).cumulant m) := by
  have he := Motion.expanded_cumulant (B.setting c) m
  rw [← P.same_size Q] at he
  apply positive ((Motion.expanded_cumulant _ m).sub he)
  intro a ha d
  rw [P.coefficient Q c h d hf ha]
  have : Module.Finite K ((A.setting c).RSpace d K) :=
    ((A.setting c).LLT_product K).choose_spec.1 d
  exact Types.positive _ ha
end Placement
end Labelled

end Collisions

end
end CommutingLifts
