module
public import PriceChain.Budget

@[expose] public section

/-!
# Finite families of paired components

No equality of dimensions, alphabets or cardinalities of the
different components is assumed. One edge already bounds the full
sum. The exact minimum is attained with one or two components.
These statements are at the level of symbol permutations.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

universe u

structure Entry (K : Type u) [Field K] where
  space : Type u
  [group : AddCommGroup space]
  [moduleK : Module K space]
  [finite : FiniteDimensional K space]
  phase : Quadruple space → UnitAddCircle

attribute [instance] Entry.group Entry.moduleK Entry.finite

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {I : Type*} [Fintype I]

abbrev Family (K : Type u) [Field K] (n : ℕ) := Series K (Vec K n)

def Entry.cost (x : Entry K) : ℕ :=
  Fintype.card K ^ finrank K x.space

def Edge (ξ : K) (A B : Family K n) (x y : Entry K) : Prop :=
  Relabel ξ (withAux p A x.phase) (withAux p B y.phase)

def Within (ξ : K) (A B : Family K n) (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
    (v : J → Entry K) (σ : Equiv.Perm J), (∀ j, Edge p ξ A B (v j) (v (σ j))) ∧
      ∑ j, (v j).cost ≤ m

variable {p} {ξ : K} {A B : Family K n} {d m : ℕ}

omit [DecidableEq K] in
lemma OneWithin.family (h : OneWithin p ξ A B d) (hm : Fintype.card K ^ d ≤ m) :
    Within p ξ A B m := by
  obtain ⟨X,a,b,c,f,hx,hr⟩ := h
  let x : Entry K := ⟨X,f⟩
  refine ⟨Unit,inferInstance,inferInstance,fun _ => x,Equiv.refl _,fun _ => hr,?_⟩
  simp only [Fintype.sum_unique]
  exact (Nat.pow_le_pow_right Fintype.card_pos hx).trans hm

omit [DecidableEq K] in
lemma TwoWithin.family (h : TwoWithin p ξ A B d) (hm : 2 * Fintype.card K ^ d ≤ m) :
    Within p ξ A B m := by
  obtain ⟨X,a,b,c,f,g,hx,hf,hg⟩ := h
  let v : Bool → Entry K := fun i => ⟨X,if i then g else f⟩
  let σ : Equiv.Perm Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
  refine ⟨Bool,inferInstance,inferInstance,v,σ,?_,?_⟩
  · intro i
    cases i
    · exact hf
    exact hg
  rw [Fintype.sum_bool]
  have hq := Nat.pow_le_pow_right (n := Fintype.card K) Fintype.card_pos hx
  exact (Nat.add_le_add hq hq).trans (by rwa [← two_mul])

lemma two_entries (v : I → ℕ) {i j : I} (h : i ≠ j) :
    v i + v j ≤ ∑ k, v k := by
  classical
  have hh := Finset.sum_le_sum_of_subset (f := v) (subset_univ ({i,j} : Finset I))
  simpa [h] using hh

end
end PhasePrices.Chain
