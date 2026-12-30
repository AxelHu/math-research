module

public import PhaseDetection.TensorContraction

@[expose] public section

/-!
# Grouping copies at each party

The permutation on the outer copy index is the same at all grouped
coordinates of a given party. Its contraction is a power even though
the local unitary acting on the grouped alphabet can mix coordinates.
-/

open Finset
open scoped Classical ComplexConjugate

namespace PhaseDetection.Tensor

variable {P A I X : Type*}

def groupedRead (D : Type*) (read : P → X → A) : P → (D → X) → (D → A) :=
  fun j t d => read j (t d)

noncomputable def groupedWeight (D : Type*) [Fintype D] (f : X → ℂ) (t : D → X) : ℂ :=
  ∏ d, f (t d)

private def switch (D I X : Type*) :
    ((I → D → X) × (I → D → X)) ≃ (D → (I → X) × (I → X)) where
  toFun z d := (fun i => z.1 i d, fun i => z.2 i d)
  invFun t := (fun i d => (t d).1 i, fun i d => (t d).2 i)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [Fintype P]

noncomputable def term (read : P → X → A) (f : X → ℂ) (σ : P → Equiv.Perm I)
    (z : (I → X) × (I → X)) : ℂ :=
  if words read z.2 = wire σ (words read z.1)
  then (∏ i, f (z.1 i)) * conj (∏ i, f (z.2 i)) else 0

private theorem term_grouped (D : Type*) [Fintype D] (read : P → X → A)
    (f : X → ℂ) (σ : P → Equiv.Perm I) (z : (I → D → X) × (I → D → X)) :
    term (groupedRead D read) (groupedWeight D f) σ z =
      ∏ d, term read f σ (switch D I X z d) := by
  have hw : words (groupedRead D read) z.2 = wire σ (words (groupedRead D read) z.1) ↔
      ∀ d, words read (switch D I X z d).2 = wire σ (words read (switch D I X z d).1) := by
    constructor
    · intro he d
      funext i j
      exact congrFun (congrFun (congrFun he i) j) d
    · intro he
      funext i j d
      exact congrFun (congrFun (he d) i) j
  unfold term
  rw [prod_ite_zero]
  simp only [hw, mem_univ, forall_true_left, prod_mul_distrib, ← map_prod]
  congr 1
  unfold groupedWeight
  rw [prod_comm, prod_comm (s := univ) (t := univ) (f := fun i d => f (z.2 i d))]
  rfl

variable [Fintype X]

theorem matchedSum_eq (read : P → X → A) (f : X → ℂ) (σ : P → Equiv.Perm I) :
    matchedSum read f σ = ∑ z, term read f σ z := by
  rw [Fintype.sum_prod_type]
  simp only [matchedSum, term]

theorem matchedSum_grouped (D : Type*) [Fintype D] (read : P → X → A)
    (f : X → ℂ) (σ : P → Equiv.Perm I) :
    matchedSum (groupedRead D read) (groupedWeight D f) σ =
      matchedSum read f σ ^ Fintype.card D := by
  rw [matchedSum_eq, matchedSum_eq]
  have hpow (a : ℂ) : a ^ Fintype.card D = ∏ _d : D, a := by simp
  rw [hpow, Fintype.prod_sum]
  exact Fintype.sum_equiv (switch D I X) _ _ (term_grouped D read f σ)

theorem power_eq_of_converts [Fintype A] {D : Type*} [Fintype D]
    {read : P → X → A} {f g : X → ℂ}
    (h : Converts (groupedRead D read) (groupedWeight D f) (groupedWeight D g))
    (σ : P → Equiv.Perm I) :
    matchedSum read f σ ^ Fintype.card D = matchedSum read g σ ^ Fintype.card D := by
  rw [← matchedSum_grouped, ← matchedSum_grouped]
  exact h.matchedSum_eq σ

end PhaseDetection.Tensor
