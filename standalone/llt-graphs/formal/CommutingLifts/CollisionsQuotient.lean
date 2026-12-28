module
public import CommutingLifts.CollisionsSend
public import CommutingLifts.CollisionsDifference

/-!
# Positive divided difference of actual LLT block products under filtered inclusion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


variable {s t : ℕ} (D : g.Setting s) (E : h.Setting t)
    (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag) (x : T → K)


open Bridge Cumulants.Alternant Cumulative
variable {D E x} (A : Alignment D E x) [CharZero K]
    {π : Part s} {ρ : Part t} {m : ℕ} {a : Fin m → ℕ}

include hc hd in
omit [CharZero K] in
theorem sends_levels {P : Matrix (Std W) (Std V) K} (h : Sends D E P π ρ)
    (x : T → K) (n : ℕ) : Carries P (piece D π x n) (piece E ρ x n) :=
  Carries.filtered P _ _ _ _ h (homogeneous D _ hc π) (homogeneous E _ hd ρ)
    (faithful E _ hd ρ) x n

include hc hd in
theorem Alignment.bounds (hx : Function.Injective x) (ha : Antitone a)
    (hs : Sends D E A.P π ρ) (n : ℕ) :
    through n (schurCoeff a (character D π m)) ≤ through n (schurCoeff a (character E ρ m)) := by
  rw [schur D hc π x n (generic_point D hx π),schur E hd ρ x n (generic_point E hx ρ)]
  exact score_le (stable _ hc π x n) (stable _ hd ρ x n)
    (sends_levels hc hd hs x n) A.injective ha

include hc hd A in
theorem Alignment.final_bound (hx : Function.Injective x) (ha : Antitone a) (π : Part s) (ρ : Part t) :
    (schurCoeff a (character D π m)).eval 1 ≤ (schurCoeff a (character E ρ m)).eval 1 := by
  rw [value_one D hc π x (generic_point D hx π),value_one E hd ρ x (generic_point E hx ρ)]
  exact score_le (stable _ hc ⊥ x 0) (stable _ hd ⊥ x 0) A.iso.fwd A.injective ha

include hc hd in
theorem Alignment.divide (hx : Function.Injective x) (hs : Sends D E A.P π ρ) (m : ℕ) :
    Difference (Fintype.card V) 1 (character D π m) (character E ρ m) := by
  have h1 := expanded_enumeration _ (Regular.symmetric D hc π x (generic_point D hx π) m)
  have h2 := expanded_enumeration _ (Regular.symmetric E hd ρ x (generic_point E hx ρ) m)
  rw [← Fintype.card_congr A.e] at h2
  apply difference h1 h2
  intro a ha
  obtain ⟨p,hp⟩ := Cumulative.divide (A.bounds hc hd hx ha hs)
    (le_antisymm (A.reverse.final_bound hd hc hx ha ρ π) (A.final_bound hc hd hx ha π ρ))
  exact ⟨p,by rw [pow_one]; exact hp.symm⟩

include hc hd in
theorem Alignment.equal (hx : Function.Injective x) (hs : Sends D E A.P π ρ)
    (hr : Sends E D A.reverse.P ρ π) (m : ℕ) : character D π m = character E ρ m := by
  have h1 := expanded_enumeration _ (Regular.symmetric D hc π x (generic_point D hx π) m)
  have h2 := expanded_enumeration _ (Regular.symmetric E hd ρ x (generic_point E hx ρ) m)
  rw [← Fintype.card_congr A.e] at h2
  apply h1.eq h2
  intro a ha
  exact through_ext fun n => le_antisymm (A.bounds hc hd hx ha hs n)
    (A.reverse.bounds hd hc hx ha hr n)

end Motion

end Collisions

end
end CommutingLifts
