module

public import OrderedSquarefree.Translation
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

/-!
# Unnormalized kernel sums

A sum along a kernel turns balance of the paired column into balance
of the first column in every slice. It also preserves previously
obtained slice identities and the remaining paired identities.
-/

noncomputable section
namespace OrderedPhases.Squarefree

open Finset
open scoped Classical

variable {I X B C : Type*} [Group B] [Group C] [Fintype B]

def kernelSet (φ : B →* C) := univ.filter fun u => φ u = 1

lemma mem_kernelSet (φ : B →* C) (u : B) : u ∈ kernelSet φ ↔ φ u = 1 := by simp [kernelSet]

lemma kernel_dvd (φ : B →* C) : (kernelSet φ).card ∣ Fintype.card B := by
  have he : (kernelSet φ).card = Nat.card φ.ker := by
    let : Fintype φ.ker := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [he, ← Nat.card_eq_fintype_card]
  exact φ.ker.card_subgroup_dvd_card

def average (φ : B →* C) (z : X × B → ℤ) := ∑ u ∈ kernelSet φ, translate u z

lemma average_apply (φ : B →* C) (z : X × B → ℤ) (x : X) (b : B) :
    average φ z (x,b) = ∑ t : B, if φ t = φ b then z (x,t) else 0 := by
  rw [average, Finset.sum_apply, kernelSet, sum_filter]
  exact Fintype.sum_equiv (Equiv.mulRight b) _ _ (fun u => by simp [translate])

variable [Fintype X] {D E : I → Type*} [∀ i, Group (E i)]
    {L : ∀ i, X → D i} {R : ∀ i, B →* E i} {s t : Finset I} {z : X × B → ℤ}

lemma total_average (φ : B →* C) (h : (∑ x, z x) = 0) :
    (∑ x, average φ z x) = 0 := by
  simp only [average, Finset.sum_apply]
  rw [sum_comm]
  simp [total_translate, h]

lemma Balanced.average (φ : B →* C) (h : Balanced (combined L R) t z) :
    Balanced (combined L R) t (average φ z) := by
  intro i hi f
  rw [Squarefree.average, map_sum]
  exact sum_eq_zero fun u _ => h.translate u i hi f

lemma Sliced.average (φ : B →* C) (h : Sliced L s z) :
    Sliced L s (average φ z) := by
  intro b i hi f
  rw [eval_int]
  simp only [Squarefree.average, Finset.sum_apply, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun u _ => by
    simpa [eval_int, translate] using h (u*b) i hi f

lemma slice_one (h : Balanced (combined L R) t z) {i : I} (hi : i ∈ t)
    (b : B) (f : D i → ℤ) :
    eval (fun x => f (L i x)) (fun x => average (R i) z (x,b)) = 0 := by
  have he := h i hi (fun y => if y.2 = R i b then f y.1 else 0)
  rw [eval_int, Fintype.sum_prod_type] at he
  rw [eval_int]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro x _
  rw [average_apply, sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases hh : R i a = R i b <;> simp [combined, paired, hh]

end OrderedPhases.Squarefree
