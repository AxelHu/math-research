import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A direct difference recursion for a finite family of tests.
The numbers h i are positive heights and w i are arbitrary rates.
-/

noncomputable section
namespace PriorityChains
open Finset

variable {ι : Type*} [DecidableEq ι]

def total (h : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, h i

def step (f : ℝ → ℝ) (b a : ℝ) := (f a - f b) / (b-a)

def contribution (h : ι → ℝ) (S : Finset ι) (f : ℝ → ℝ) (A : Finset ι) :=
  if A ⊆ S then total h A * f (total h A) else 0

def bound (h w : ι → ℝ) : ℕ → Finset ι → (ℝ → ℝ) → ℝ
  | 0, _, _ => 0
  | n+1, S, f =>
    ∑ i ∈ S, (h i * (f (total h S))^2 +
      (h i)^2 * bound h w n (S.erase i) (step f (total h S))) / (w i / total w S)

theorem split_scalar (f : ℝ → ℝ) (a b : ℝ) :
    a*f a = a*f b + (b-a)*(a*step f b a) := by
  by_cases he : b = a
  · simp [he]
  unfold step
  field_simp [sub_ne_zero.mpr he]
  ring

theorem subset_erase_iff {A S : Finset ι} (h : A ⊆ S) (i : ι) :
    A ⊆ S.erase i ↔ i ∉ A := by
  constructor
  · exact fun h' hi => (mem_erase.mp (h' hi)).1 rfl
  · intro hi j hj
    exact mem_erase.mpr ⟨by rintro rfl; exact hi hj,h hj⟩

theorem split_contribution (h : ι → ℝ) (S A : Finset ι) (f : ℝ → ℝ) :
    contribution h S f A =
      ∑ i ∈ S, h i * ((if i ∈ A ∧ A ⊆ S then f (total h S) else 0) +
        contribution h (S.erase i) (step f (total h S)) A) := by
  by_cases hAS : A ⊆ S
  · have h₁ : S.filter (fun i => i ∈ A) = A := by
      ext i
      exact mem_filter.trans ⟨fun hi => hi.2,fun hi => ⟨hAS hi,hi⟩⟩
    have h₂ : S.filter (fun i => i ∉ A) = S \ A := by ext; simp
    have h₃ : ∑ i ∈ S \ A, h i = total h S - total h A :=
      eq_sub_of_add_eq (sum_sdiff hAS)
    simp only [contribution,hAS,if_true,and_true,subset_erase_iff hAS,mul_add,
      mul_ite,mul_zero,sum_add_distrib,← sum_filter,h₁,h₂,← sum_mul,h₃]
    exact split_scalar f (total h A) (total h S)
  · have hn (i : ι) : ¬ A ⊆ S.erase i := fun ht => hAS (ht.trans (erase_subset i S))
    simp [contribution,hAS,hn]

end PriorityChains
