import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic

/-!
# Factoring sums over disjoint sets of coordinates

Functions outside the active set are pinned to one letter. This keeps a
single type of assignment throughout the inclusion-exclusion argument.
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
variable (d : A) (s t : Finset J)

def pinned : Finset (J → A) := univ.filter fun x => ∀ i, i ∉ s → x i = d

@[simp]
theorem mem_pinned (x : J → A) : x ∈ pinned d s ↔ ∀ i, i ∉ s → x i = d := by
  simp [pinned]

@[simp]
theorem pinned_univ : pinned d (univ : Finset J) = univ := by
  ext x
  simp

@[simp]
theorem pinned_empty : pinned d (∅ : Finset J) = {fun _ => d} := by
  ext x
  simp [funext_iff]

def mask (x : J → A) (i : J) : A := if i ∈ s then x i else d

@[simp]
theorem mask_mem (x : J → A) : mask d s x ∈ pinned d s :=
  (mem_pinned d s _).mpr fun _ hi => if_neg hi

omit [Fintype J] [Fintype A] in
theorem mask_eq (x : J → A) (i : J) (hi : i ∈ s) : mask d s x i = x i :=
  if_pos hi

theorem pinned_ext {x y : J → A} (hx : x ∈ pinned d s) (hy : y ∈ pinned d s)
    (hxy : ∀ i ∈ s, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ s
  · exact hxy i hi
  · exact ((mem_pinned d s x).mp hx i hi).trans ((mem_pinned d s y).mp hy i hi).symm

omit [Fintype J] [Fintype A] in
def LocalOn (s : Finset J) (F : (J → A) → ℂ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → F x = F y

theorem split_pinned (h : Disjoint s t) (F G : (J → A) → ℂ)
    (hF : LocalOn s F) (hG : LocalOn t G) :
    (∑ x ∈ pinned d (s ∪ t), F x * G x) =
      (∑ x ∈ pinned d s, F x) * ∑ x ∈ pinned d t, G x := by
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product (pinned d s) (pinned d t) (fun p => F p.1 * G p.2)]
  refine sum_bij (fun x _ => (mask d s x, mask d t x)) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_product.mpr ⟨mask_mem _ _ _, mask_mem _ _ _⟩
  · intro x hx y hy he
    apply pinned_ext d _ hx hy
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (mask_eq d s x i hi).symm.trans
        ((congrFun (congrArg Prod.fst he) i).trans (mask_eq d s y i hi))
    · exact (mask_eq d t x i hi).symm.trans
        ((congrFun (congrArg Prod.snd he) i).trans (mask_eq d t y i hi))
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    let z (i : J) := if i ∈ s then x i else y i
    refine ⟨z, (mem_pinned _ _ _).mpr ?_, Prod.ext ?_ ?_⟩
    · intro i hi
      have hs : i ∉ s := fun hh => hi (mem_union_left _ hh)
      have ht : i ∉ t := fun hh => hi (mem_union_right _ hh)
      exact (if_neg hs).trans ((mem_pinned _ _ _).mp hy i ht)
    · apply pinned_ext d s (mask_mem _ _ _) hx
      intro i hi
      exact (mask_eq d s z i hi).trans (if_pos hi)
    · apply pinned_ext d t (mask_mem _ _ _) hy
      intro i hi
      exact (mask_eq d t z i hi).trans (if_neg (disjoint_left.mp h.symm hi))
  · intro x _
    exact congrArg₂ (· * ·)
      (hF _ _ fun i hi => (mask_eq d s x i hi).symm)
      (hG _ _ fun i hi => (mask_eq d t x i hi).symm)

theorem pinned_sum (f : J → A → ℂ) :
    (∑ x ∈ pinned d s, ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, ∑ a, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : Disjoint ({i} : Finset J) s := disjoint_singleton_left.mpr hi
    rw [prod_insert hi, ← ih]
    simp_rw [prod_insert hi]
    rw [← singleton_union, split_pinned d {i} s h (fun x => f i (x i))
      (fun x => ∏ j ∈ s, f j (x j)) ?_ ?_]
    · congr 1
      refine sum_bij (fun x _ => x i) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro x hx y hy he
        apply pinned_ext d _ hx hy
        intro j hj
        simpa [mem_singleton.mp hj] using he
      · intro a _
        exact ⟨mask d {i} (fun _ => a), mask_mem _ _ _, mask_eq _ _ _ i (mem_singleton_self i)⟩
    · intro x y hxy
      exact congrArg (f i) (hxy i (mem_singleton_self i))
    · intro x y hxy
      exact prod_congr rfl fun j hj => congrArg (f j) (hxy j hj)

end
end FourierEnvelopes
