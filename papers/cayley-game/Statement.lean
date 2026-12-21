import CayleyGame

/-!
# Main formal statements

The transfer theorem uses the actual quotient of the row type.
The second-order statements quantify over ordinary alternating
lists with a prescribed integral multiplicity. The Pauli exclusion
uses the algebraic commutation and eigenvector laws.
-/

open CayleyGame Subgroup

section Tables

variable {I X Q : Type*} [Fintype I] [Nonempty I] [Finite X] (L : I → X → Q)

example (D : Type*) [Group D] [Fintype D] [MulAction D X] (hL : Symmetries D L)
    (w : List (MulAction.orbitRel.Quotient D X)) (hw : Cancels (quotientTable D L) w) :
    ∃ v : List X, Cancels L v ∧ ∀ f : X → ℤ,
      alternating f v = (Fintype.card D : ℤ) ^ exponent D X (Fintype.card I) *
        alternating (fun z : MulAction.orbitRel.Quotient D X => orbitSum D f z.out) w :=
  quotient_transfer D hL hw

example [Fintype Q] [DecidableEq Q] (m : ℤ) (c : Certificate L m)
    (v : List X) (hm : Even m)
    (h0 : ∀ i q, alternating (delta q) (v.map (L i)) = 0)
    (h2 : ∀ i p q, p ≠ q → m ∣ mixed (delta p) (delta q) (v.map (L i))) :
    2*m ∣ alternating (fun x => c.w x ^ 2) v :=
  c.obstruction h0 hm h2

end Tables

section Cayley

variable {H : Type*} [Group H] [Fintype H]

example (N : Subgroup H) [N.Normal] [Fintype N] [IsCyclic (H ⧸ N)] :
    ∃ v : List (Row H), Cancels question v ∧
      Multiple (Fintype.card N ^ exponent N (Row H) (Fintype.card H)) v :=
  cyclic_lift N

example : ∃ (j : ℕ) (v : List (Row H)), Cancels question v ∧ Multiple (Fintype.card H ^ j) v :=
  order_power

variable [DecidableEq H] (P : Sylow 2 H)

example (ho : Odd (Fintype.card H)) : ∃ v : List (Row H), Refutation v :=
  odd_refutation ho

example : (∃ v : List (Row H), Refutation v) ↔ IsCyclic P :=
  refutation_iff P

example (k : ℤ) : Passes H k ↔ Even k ∨ IsCyclic P :=
  passes_iff P k

example (k : ℤ) (hk : Odd k) :
    Passes H k ↔ ∃ v : List (Row H), Refutation v :=
  passes_odd_iff hk

example (k : ℤ) : PassesMod H 4 k ↔ Even k ∨ IsCyclic P :=
  mod_four_iff P k

example (k : ℤ) : PassesMod H 2 k ↔ Even k ∨ IsCyclic P ∨
    (IsKleinFour P ∧ normalizer (P : Set H) ≤ centralizer (P : Set H)) :=
  mod_two_iff P k

example (m k : ℤ) : PassesMod H m k ↔ Even k ∨ IsCyclic P ∨ Odd m ∨
    (¬ 4 ∣ m ∧ IsKleinFour P ∧ normalizer (P : Set H) ≤ centralizer (P : Set H)) :=
  passes_mod_iff P m k

example (m k : ℤ) (c : Certificate (question (H := H)) m)
    (hm : Even m) (hp : 0 < m) (hd : c.OddDefect) (hk : Odd k) :
    ¬ PassesMod H m k :=
  c.no_pass hm hp hd hk

example {M V : Type*} [Ring M] [AddCommGroup V] [Module M V]
    (h : IsCyclic P ∨ (IsKleinFour P ∧ normalizer (P : Set H) ≤ centralizer (P : Set H)))
    (A : H → H → M) (v : V) : ¬ PauliLaws A v :=
  no_pauli ((binary_classification P).mpr h) A v

end Cayley
