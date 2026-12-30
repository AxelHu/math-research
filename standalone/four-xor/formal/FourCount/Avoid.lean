module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Module

namespace FourCount

noncomputable section

abbrev F := ZMod 2
abbrev Space (n : ℕ) := Fin n → F
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F

lemma card_space (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V] :
    Nat.card V = 2 ^ finrank F V := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card]

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

lemma preimage_bound (B : Submodule F V) (T : V →ₗ[F] V) :
    finrank F (B.comap T) ≤ finrank F B + finrank F (LinearMap.ker T) := by
  let U := B.comap T
  let g := T.domRestrict U
  have hr : LinearMap.range g ≤ B := by
    rw [show g = T.domRestrict U from rfl, LinearMap.range_domRestrict]
    exact Submodule.map_le_iff_le_comap.mpr le_rfl
  have hk : finrank F (LinearMap.ker g) ≤ finrank F (LinearMap.ker T) := by
    let f := U.subtype.comp (LinearMap.ker g).subtype
    have hf : Function.Injective f :=
      U.subtype_injective.comp (LinearMap.ker g).subtype_injective
    rw [← LinearMap.finrank_range_of_inj hf]
    apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    exact x.2
  have hm := Submodule.finrank_mono hr
  have he := g.finrank_range_add_finrank_ker
  change finrank F U ≤ _
  omega

lemma avoid_three (A B C : Submodule F V)
    (ha : finrank F A + 2 ≤ finrank F V)
    (hb : finrank F B + 2 ≤ finrank F V)
    (hc : finrank F C + 2 ≤ finrank F V) :
    ∃ x : V, x ∉ A ∧ x ∉ B ∧ x ∉ C := by
  classical
  have hq (S : Submodule F V) (hs : finrank F S + 2 ≤ finrank F V) :
      4 * (S : Set V).ncard ≤ Nat.card V := by
    rw [← Nat.card_coe_set_eq]
    change 4 * Nat.card S ≤ Nat.card V
    rw [card_space, card_space, mul_comm, show 4 = 2^2 by rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hs
  have hpos : 0 < Nat.card V := by rw [card_space]; positivity
  have e := Set.ncard_union_le (A : Set V) (B : Set V)
  have f := Set.ncard_union_le ((A : Set V) ∪ B) (C : Set V)
  by_contra! hx
  have he : (A : Set V) ∪ B ∪ C = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases a : x ∈ A
    · exact .inl (.inl a)
    by_cases b : x ∈ B
    · exact .inl (.inr b)
    exact .inr (hx x a b)
  rw [he, Set.ncard_univ] at f
  have := hq A ha
  have := hq B hb
  have := hq C hc
  omega

end

end FourCount
