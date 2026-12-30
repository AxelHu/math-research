module
public import CommutingLifts.ThreeLaneCapacity
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Recursive standard exponents count paths, with all multiplicities retained
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

namespace Histories

variable {A B : Type*} [Fintype B]

def options (H : B → Finset A) (a : A) := univ.filter fun i => a ∈ H i

/-- At the next node put exponents 0 through m-1 under any given tail appearing
in m children. Nothing here requires the child sets to be nested. -/
def stack (H : B → Finset A) : Finset (Σ _ : A, ℕ) :=
  (univ.biUnion H).sigma fun a => range #(options H a)

theorem mem_stack (H : B → Finset A) (a : A) (k : ℕ) :
    (⟨a,k⟩ : Σ _ : A, ℕ) ∈ stack H ↔ k < #(options H a) := by
  simp only [stack, mem_sigma, mem_range, and_iff_right_iff_imp]
  intro h
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
  exact mem_biUnion.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

theorem card_stack (H : B → Finset A) : #(stack H) = ∑ i, #(H i) := by
  unfold stack
  rw [card_sigma]
  simp only [card_range, options, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (subset_biUnion_of_mem _ hi)]

inductive Tree (B : Type) : ℕ → Type where
  | tip (alive : Prop) : Tree B 0
  | node {n : ℕ} (branches : B → Tree B n) : Tree B (n+1)

abbrev Powers : ℕ → Type
  | 0 => Unit
  | n+1 => Σ _ : Powers n, ℕ

variable {B : Type} [Fintype B]

def paths : {n : ℕ} → Tree B n → ℕ
  | _, .tip p => if p then 1 else 0
  | _, .node t => ∑ i, paths (t i)

def admissible : {n : ℕ} → Tree B n → Finset (Powers n)
  | _, .tip p => if p then {()} else ∅
  | _, .node t => stack fun i => admissible (t i)

theorem count {n : ℕ} (t : Tree B n) : #(admissible t) = paths t := by
  induction t with
  | tip p => by_cases h : p <;> simp [admissible, paths, Powers, h]
  | node t ih => rw [admissible, paths]
                 exact (card_stack (fun i => admissible (t i))).trans (sum_congr rfl (fun i _ => ih i))

end Histories

end ThreeLane

end
end CommutingLifts
