module
public import PriceParity.Weights

@[expose] public section

/-!
# Recovering the number of objects with no defects

A finite inclusion-exclusion induction subtracts a single additional
constraint at a time. It only uses cardinalities of intersections.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

variable {A B D : Type*} [Finite A] [Finite B] [Finite D]

omit [Finite B] [Finite D] in
lemma card_subtract (p q : A → Prop) :
    Nat.card {a // p a ∧ ¬ q a} =
      Nat.card {a // p a} - Nat.card {a // p a ∧ q a} := by
  classical
  let _ := Fintype.ofFinite A
  let e (r : A → Prop) : {a // p a ∧ r a} ≃ {a : {a // p a} // r a} :=
    ⟨fun a => ⟨⟨a,a.property.1⟩,a.property.2⟩,
      fun a => ⟨a,a.val.property,a.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr (e (fun a => ¬q a)),Nat.card_congr (e q)]
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_compl (fun a : {a // p a} => q a)

def mixed (f : A → D → Prop) (s : Set D) (t : Finset D) :=
  Nat.card {a // (∀ d ∈ s, f a d) ∧ ∀ d ∈ t, ¬ f a d}

omit [Finite B] [Finite D] in
lemma mixed_step [DecidableEq D] (f : A → D → Prop) (s : Set D) (t : Finset D) (i : D) :
    mixed f s (insert i t) = mixed f s t - mixed f (insert i s) t := by
  unfold mixed
  have h := card_subtract (fun a => (∀ d ∈ s, f a d) ∧ ∀ d ∈ t, ¬ f a d) (fun a => f a i)
  simpa only [Finset.forall_mem_insert,Set.forall_mem_insert,and_assoc,and_comm,and_left_comm]
    using h

theorem no_defects (f : A → D → Prop) (g : B → D → Prop)
    (h : ∀ s : Set D, Nat.card {a // ∀ d ∈ s, f a d} = Nat.card {b // ∀ d ∈ s, g b d}) :
    Nat.card {a // ∀ d, ¬ f a d} = Nat.card {b // ∀ d, ¬ g b d} := by
  classical
  let _ := Fintype.ofFinite D
  have hh (t : Finset D) (s : Set D) : mixed f s t = mixed g s t := by
    induction t using Finset.induction_on generalizing s with
    | empty => simpa [mixed] using h s
    | @insert i t hi ih => rw [mixed_step,mixed_step,ih,ih]
  simpa [mixed] using hh univ ∅


end
end PhasePrices.Parity
