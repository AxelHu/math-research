module
public import CommutingLifts.CollisionsLabelSquares

/-!
# Cumulative profile inequalities on blocks under arbitrary identifications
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
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


open MvPolynomial Filtered Reindex

variable {A B D} {P : Matrix (Std B.V) (Std A.V) K}
    {Q : Matrix (Std D.V) (Std B.V) K}
    {c : I → Clr s} {π σ : Part s}


omit [Fintype I]
open Cumulative Cumulants.Alternant

omit [LinearOrder I] in
theorem spread_value (A : Labelled I) (c : I → Clr s) (π : Part s) (m : ℕ) :
    character (A.setting c) π m = character A.fresh (spread (A.setting c) π) m := by
  trans character (separate (A.setting c)) (spread (A.setting c) π) m
  · unfold character
    refine congrArg enumerate (funext fun w => ?_)
    simp only [Grid.Setting.value,Grid.Setting.total,relate]
    rfl
  · rfl

omit [LinearOrder I] in
theorem expanded (A : Labelled I) (c : I → Clr s) (π : Part s) (m : ℕ) :
    Expanded (Fintype.card A.V) (character (A.setting c) π m) := by
  rw [spread_value]
  exact expanded_enumeration _ (Regular.symmetric _ (separate_inj A.base) _ _
    (generic_point A.fresh (A.injective_sample ℚ) _) m)

namespace CarriesAt

theorem filtered (hp : CarriesAt A B P c π) (u : B.T → K) (j : ℕ) :
    Carries P (piece A.fresh (spread (A.setting c) π) (u ∘ A.relabel B) j)
      (piece B.fresh (spread (B.setting c) π) u j) := by
  have h := Carries.filtered P _ _ _ _ (Carries.of_factor hp.square) (rename_degree A B K c π)
    (basis_degree (B.setting c) π) (basis_inj (B.setting c) π) u j
  have he : ((basis (A.setting c) K π).map (rename (A.relabel B))).map (eval u) =
      (basis (A.setting c) K π).map (eval (u ∘ A.relabel B)) :=
    Matrix.ext fun _ _ => eval_rename _ _ _
  rw [he,deg,deg,← spread_weight,← spread_weight (B.setting c)] at h
  exact h

variable [CharZero K] {U : Type u} [Fintype U] (e : U ≃ A.V) (f : U ≃ B.V)
    (he : ∀ σ : Perm U, P * action K (e.permCongr σ) = action K (f.permCongr σ) * P)
    (hi : Function.Injective P.mulVec)

include he hi in
omit [LinearOrder I] in
theorem monotone {S : Submodule K (Std A.V → K)} {T : Submodule K (Std B.V → K)}
    (hs : Invariant S) (ht : Invariant T) (h : Carries P S T)
    {a : Fin m → ℕ} (ha : Antitone a) :
    Types.score (act hs) a ≤ Types.score (act ht) a := by
  have hh : h.restrict ∈ Virtual.hom (Types.change e (act hs)) (Types.change f (act ht)) := by
    intro σ x
    apply Subtype.ext
    change P *ᵥ (action K (e.permCongr σ) *ᵥ x.val) =
      action K (f.permCongr σ) *ᵥ (P *ᵥ x.val)
    rw [mulVec_mulVec,mulVec_mulVec,he]
  rw [← Types.change_score e (act hs),← Types.change_score f (act ht)]
  exact Types.embedding hh (fun _ _ h' => Subtype.ext (hi (congrArg Subtype.val h'))) ha

include he hi in
theorem bounds (hp : CarriesAt A B P c π) {a : Fin m → ℕ} (ha : Antitone a) (j : ℕ) :
    through j (schurCoeff a (character (A.setting c) π m)) ≤
      through j (schurCoeff a (character (B.setting c) π m)) := by
  let y := B.sample K
  let x := y ∘ A.relabel B
  have hx := (B.injective_sample K).comp (A.relabel B).injective
  rw [spread_value,spread_value,schur A.fresh (separate_inj A.base) _ x j
    (generic_point A.fresh hx _),schur B.fresh (separate_inj B.base) _ y j
    (generic_point B.fresh (B.injective_sample K) _)]
  exact monotone e f he hi (stable _ (separate_inj A.base) _ _ _)
    (stable _ (separate_inj B.base) _ _ _) (hp.filtered y j) ha

end CarriesAt
end Labelled

end Collisions

end
end CommutingLifts
