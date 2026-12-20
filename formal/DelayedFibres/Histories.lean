import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! Exact observed rows, reachable terminal states, and the first hitting bound. -/
noncomputable section
namespace DelayedFibres

open Finset
open scoped Classical

variable {α : Type*} (raw : Finset α) (a c : α → ℝ) (l : ℝ)

def fibre (y : ℝ) := raw.filter (fun d => a d + l * c d = y)

def step (previous : Finset ℝ) (y : ℝ) :=
  previous.biUnion (fun x => (fibre raw a c l (y - l * x)).image c)

theorem step_exact (previous : Finset ℝ) (y z : ℝ) :
    z ∈ step raw a c l previous y ↔
      ∃ x ∈ previous, ∃ d ∈ raw, a d + l * (c d + x) = y ∧ c d = z := by
  simp only [step, fibre, mem_biUnion, mem_image, mem_filter]
  constructor
  · rintro ⟨x, hx, d, ⟨hd, h⟩, he⟩
    exact ⟨x, hx, d, hd, by rw [mul_add, ← add_assoc, h, sub_add_cancel], he⟩
  · rintro ⟨x, hx, d, hd, h, he⟩
    rw [mul_add, ← add_assoc] at h
    exact ⟨x, hx, d, ⟨hd, eq_sub_of_add_eq h⟩, he⟩

def terminal (ys : List ℝ) := ys.foldl (step raw a c l) ({0} : Finset ℝ)

def nextValues (states : Finset ℝ) :=
  states.biUnion (fun x => raw.image (fun d => a d + l * (c d + x)))

variable {G : ℕ} (bound : ∀ y, (fibre raw a c l y).card ≤ G)
include bound

theorem step_count (previous : Finset ℝ) (y : ℝ) :
    (step raw a c l previous y).card ≤ previous.card * G := by
  exact card_biUnion_le_card_mul previous _ G fun x _ => card_image_le.trans (bound _)

theorem fold_count (ys : List ℝ) (previous : Finset ℝ) :
    (ys.foldl (step raw a c l) previous).card ≤ previous.card * G ^ ys.length := by
  induction ys generalizing previous with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, List.length_cons, pow_succ']
    exact (ih _).trans ((Nat.mul_le_mul_right _ (step_count raw a c l bound previous y)).trans_eq
      (Nat.mul_assoc _ _ _))

theorem terminal_count (ys : List ℝ) :
    (terminal raw a c l ys).card ≤ G ^ ys.length := by
  simpa only [terminal, card_singleton, one_mul] using
    fold_count raw a c l bound ys ({0} : Finset ℝ)

theorem visible_count (ys : List ℝ) :
    (nextValues raw a c l (terminal raw a c l ys)).card ≤ G ^ ys.length * raw.card := by
  exact (card_biUnion_le_card_mul (terminal raw a c l ys)
    (fun x => raw.image (fun d => a d + l * (c d + x))) raw.card fun _ _ => card_image_le).trans
      (Nat.mul_le_mul_right _ (terminal_count raw a c l bound ys))

end DelayedFibres
