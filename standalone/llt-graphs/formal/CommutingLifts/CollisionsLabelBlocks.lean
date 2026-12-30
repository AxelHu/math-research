module
public import CommutingLifts.CollisionsLabelEval

/-!
# Block products agree off the changed pair and satisfy a divided comparison in general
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
open Alternant Cumulative

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P : Matrix Y X K} {R : Matrix X Y K}

omit [LinearOrder I] [DecidableEq Y] in
theorem inj_of_left (hl : R * P = 1) : Function.Injective P.mulVec := by
  have hf : Function.LeftInverse R.mulVec P.mulVec :=
    fun _ => by rw [mulVec_mulVec,hl,Matrix.one_mulVec]
  exact hf.injective

omit [LinearOrder I] in
theorem inverse_action (hl : R * P = 1) (hr : P * R = 1)
    {a : Matrix X X K} {b : Matrix Y Y K} (he : P * a = b * P) : R * b = a * R := by
  calc
    _ = R * b * (P * R) := by rw [hr,Matrix.mul_one]
    _ = R * (b * P) * R := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    _ = a * R := by rw [← he,← Matrix.mul_assoc,hl,Matrix.one_mul]

end
namespace CarriesAt

variable [CharZero K] {U : Type u} [Fintype U] (e : U ≃ A.V) (f : U ≃ B.V)
    (he : ∀ σ : Perm U, P * action K (e.permCongr σ) = action K (f.permCongr σ) * P)
    {R : Matrix (Std A.V) (Std B.V) K} (hl : R * P = 1) (hr : P * R = 1)

include he hl hr in
theorem equal (hp : CarriesAt A B P c π) (hq : CarriesAt B A R c π) (m : ℕ) :
    character (A.setting c) π m = character (B.setting c) π m := by
  have hv := B.expanded c π m
  rw [← Fintype.card_congr f,Fintype.card_congr e] at hv
  apply (A.expanded c π m).eq hv
  intro a ha
  apply through_ext
  intro j
  exact le_antisymm (hp.bounds e f he (inj_of_left hl) ha j)
    (hq.bounds f e (fun σ => inverse_action hl hr (he σ)) (inj_of_left hr) ha j)

include he in
omit [LinearOrder I] in
theorem last (hP : Carries P (A.origin K) (B.origin K)) (hi : Function.Injective P.mulVec)
    (c : I → Clr s) (π : Part s) {a : Fin m → ℕ} (ha : Antitone a) :
    (schurCoeff a (character (A.setting c) π m)).eval 1 ≤
      (schurCoeff a (character (B.setting c) π m)).eval 1 := by
  rw [spread_value,spread_value,value_one A.fresh (separate_inj A.base) _ _
    (generic_point _ (A.injective_sample K) _),value_one B.fresh (separate_inj B.base) _ _
    (generic_point _ (B.injective_sample K) _)]
  exact monotone e f he hi (stable _ (separate_inj A.base) _ _ _)
    (stable _ (separate_inj B.base) _ _ _) hP ha

include he hl hr in
theorem compare (hp : CarriesAt A B P c π) (hq : Carries R (B.origin K) (A.origin K)) (m : ℕ) :
    Difference (Fintype.card A.V) 1 (character (A.setting c) π m) (character (B.setting c) π m) := by
  have hv := B.expanded c π m
  rw [← Fintype.card_congr f,Fintype.card_congr e] at hv
  apply Cumulative.difference (A.expanded c π m) hv
  intro a ha
  have hu := le_antisymm
    (last f e (fun σ => inverse_action hl hr (he σ)) hq (inj_of_left hr) c π ha)
    (last e f he hp.ground (inj_of_left hl) c π ha)
  obtain ⟨p,hp⟩ := Cumulative.divide (hp.bounds e f he (inj_of_left hl) ha) hu
  exact ⟨p,by rw [pow_one]; exact hp.symm⟩

end CarriesAt
end Labelled

end Collisions

end
end CommutingLifts
