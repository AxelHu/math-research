module
public import CommutingLifts.PrismArcsStep
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Algebra.Operations

/-!
# Linear comparison of two subquotients by maps on representatives
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

variable {S V W : Type*} [CommRing S]
  [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]

/-- The quotient of the upper submodule by the relations it inherits
from the lower submodule of the same space. -/
structure Cell (S V : Type*) [CommRing S] [AddCommGroup V] [Module S V] where
  hi : Submodule S V
  lo : Submodule S V

namespace Cell

variable (P : Cell S V) (Q : Cell S W)

abbrev relations := P.lo.comap P.hi.subtype
abbrev Space := P.hi ⧸ P.relations

def cls := P.relations.mkQ

theorem exact (a : P.hi) : P.cls a = 0 ↔ (a : V) ∈ P.lo :=
  Submodule.Quotient.mk_eq_zero P.relations

theorem same (a b : P.hi) : P.cls a = P.cls b ↔ (a : V) - b ∈ P.lo :=
  Submodule.Quotient.eq P.relations

theorem onto : Function.Surjective P.cls := Submodule.mkQ_surjective _

theorem zero (h : ∀ a ∈ P.hi, a ∈ P.lo) (z : P.Space) : z = 0 := by
  obtain ⟨a,rfl⟩ := P.onto z
  exact (P.exact a).mpr (h a a.property)

def lift (f : V →ₗ[S] W) (hf : ∀ a ∈ P.hi, f a ∈ Q.hi)
    (hr : ∀ a ∈ P.hi, a ∈ P.lo → f a ∈ Q.lo) : P.Space →ₗ[S] Q.Space :=
  let g := (f.comp P.hi.subtype).codRestrict Q.hi (fun a => hf a a.property)
  P.relations.liftQ (Q.cls.comp g) (by
    intro a ha
    exact (Q.exact _).mpr (hr a a.property ha))

theorem lift_cls (f : V →ₗ[S] W) (hf : ∀ a ∈ P.hi, f a ∈ Q.hi)
    (hr : ∀ a ∈ P.hi, a ∈ P.lo → f a ∈ Q.lo) (a : P.hi) :
    P.lift Q f hf hr (P.cls a) = Q.cls ⟨f a,hf a a.property⟩ := rfl

def equiv (f : V →ₗ[S] W) (hf : ∀ a ∈ P.hi, f a ∈ Q.hi)
    (hr : ∀ a ∈ P.hi, f a ∈ Q.lo ↔ a ∈ P.lo)
    (hs : ∀ b ∈ Q.hi, ∃ a ∈ P.hi, f a - b ∈ Q.lo) : P.Space ≃ₗ[S] Q.Space := by
  let g := P.lift Q f hf (fun a ha => (hr a ha).mpr)
  refine LinearEquiv.ofBijective g ⟨?_,?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨a,rfl⟩ := P.onto z
    exact (P.exact _).mpr ((hr a a.property).mp ((Q.exact ⟨f a,hf a a.property⟩).mp hz))
  · intro z
    obtain ⟨b,rfl⟩ := Q.onto z
    obtain ⟨a,ha,he⟩ := hs b b.property
    exact ⟨P.cls ⟨a,ha⟩,(Q.same ⟨f a,hf a ha⟩ b).mpr he⟩

theorem equiv_cls (f : V →ₗ[S] W) (hf : ∀ a ∈ P.hi, f a ∈ Q.hi)
    (hr : ∀ a ∈ P.hi, f a ∈ Q.lo ↔ a ∈ P.lo)
    (hs : ∀ b ∈ Q.hi, ∃ a ∈ P.hi, f a - b ∈ Q.lo) (a : P.hi) :
    P.equiv Q f hf hr hs (P.cls a) = Q.cls ⟨f a,hf a a.property⟩ := rfl

end Cell

section Multiples

variable (S) {R : Type*} [CommRing R] [Algebra S R]

def multiples (a : R) : Submodule S R := (LinearMap.mulLeft S a).range
def killed (a : R) : Submodule S R := (LinearMap.mulLeft S a).ker
def scaled (a b : R) : Submodule S R := (killed S b).map (LinearMap.mulLeft S a)

@[simp] theorem mem_multiples (a z : R) : z ∈ multiples S a ↔ ∃ r, a * r = z := Iff.rfl
@[simp] theorem mem_killed (a z : R) : z ∈ killed S a ↔ a * z = 0 := Iff.rfl
@[simp] theorem mem_scaled (a b z : R) :
    z ∈ scaled S a b ↔ ∃ r, b * r = 0 ∧ a * r = z := Iff.rfl

theorem mem_both (a b z : R) :
    z ∈ multiples S a ⊔ multiples S b ↔ ∃ r s, a * r + b * s = z := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨r,rfl⟩,_,⟨s,rfl⟩,h⟩
    exact ⟨r,s,h⟩
  · rintro ⟨r,s,h⟩
    exact ⟨_,⟨r,rfl⟩,_,⟨s,rfl⟩,h⟩

end Multiples

end PrismArcs

end
end CommutingLifts
