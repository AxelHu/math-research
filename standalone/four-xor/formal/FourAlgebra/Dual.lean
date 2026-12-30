module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-!
# The commutator bound for two polarizations

No common exponent or matrix representation of the finite abelian group
is needed. A restricted character on the difference image encodes the
second part of the commutator. Dedekind independence bounds the number
of possible characters without assuming their extension to the full group.
-/

namespace FourAlgebra

section Dual

variable {G A : Type*} [AddCommGroup G] [Finite G] [AddCommGroup A]

/-- An injective scalar character bounds the size of the dual of any
finite abelian group, even if not every character takes values in A. -/
theorem dual_size (ψ : AddChar A ℂ) (hψ : Function.Injective ψ) :
    Finite (G →+ A) ∧ Nat.card (G →+ A) ≤ Nat.card G := by
  classical
  let := Fintype.ofFinite G
  let χ : (G →+ A) → (Multiplicative G →* ℂ) := fun f =>
    { toFun := fun x => ψ (f x.toAdd)
      map_one' := by simp
      map_mul' := by
        intro x y
        change ψ (f (x.toAdd + y.toAdd)) = ψ (f x.toAdd) * ψ (f y.toAdd)
        rw [map_add, AddChar.map_add_eq_mul] }
  have hi : Function.Injective χ := by
    intro f g h
    ext x
    apply hψ
    exact congrArg (fun c : Multiplicative G →* ℂ => c (Multiplicative.ofAdd x)) h
  have hlin := (linearIndependent_monoidHom (Multiplicative G) ℂ).comp χ hi
  have hf := hlin.finite
  refine ⟨hf, ?_⟩
  let := Fintype.ofFinite (G →+ A)
  have hc := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi] at hc
  rw [Nat.card_eq_fintype_card, Nat.card_congr (Multiplicative.ofAdd : G ≃ Multiplicative G),
    Nat.card_eq_fintype_card]
  exact hc

/-- If J is left-nondegenerate, and T,U polarize J and J(M·,·),
respectively, the image order of [T,M] is at most the square of that
of U-T. The endomorphism M need not be invertible for this bound. -/
theorem commutator_bound (ψ : AddChar A ℂ) (hψ : Function.Injective ψ)
    (J : G →+ G →+ A) (hJ : Function.Injective J) (T U M : G →+ G)
    (hT : ∀ x y, J (T x) y + J x (T y) = J x y)
    (hU : ∀ x y, J (M (U x)) y + J (M x) (U y) = J (M x) y) :
    Nat.card (Set.range (T.comp M - M.comp T)) ≤ Nat.card (Set.range (U-T)) ^ 2 := by
  classical
  let D := U-T
  let C := T.comp M - M.comp T
  have hformula (x y : G) :
      J (C x) y = J (M (D x)) y + J (M x) (D y) := by
    simp only [C, D, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      map_sub]
    have ht := hT (M x) y
    have hu := hU x y
    rw [eq_sub_iff_add_eq.mpr ht, eq_sub_iff_add_eq.mpr hu]
    abel
  let test (x : G) : D.range × (D.range →+ A) :=
    (D.rangeRestrict x, (J (M x)).comp D.range.subtype)
  have htest {x y : G} (he : test x = test y) : C x = C y := by
    have h₁ : D x = D y := congrArg (fun p => (p.1 : G)) he
    apply hJ
    ext z
    have h₂ : J (M x) (D z) = J (M y) (D z) :=
      congrArg (fun p => p.2 (D.rangeRestrict z)) he
    rw [hformula, hformula, h₁, h₂]
  choose rep hrep using (fun z : Set.range C => z.property)
  have hin : Function.Injective (fun z : Set.range C => test (rep z)) := by
    intro x y he
    apply Subtype.ext
    rw [← hrep x, ← hrep y]
    exact htest he
  obtain ⟨_, hsize⟩ := dual_size (G := D.range) ψ hψ
  have hcard := Nat.card_le_card_of_injective _ hin
  rw [Nat.card_prod] at hcard
  rw [sq]
  exact hcard.trans (Nat.mul_le_mul_left _ hsize)

end Dual

end FourAlgebra
