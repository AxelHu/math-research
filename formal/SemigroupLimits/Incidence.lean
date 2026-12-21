import SemigroupLimits.Column
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Counting-measure contraction along arbitrary finite incidences

Each row is measured only in the coordinates it sees. The proof retains
all other incidences after eliminating a coordinate. There is no bound on
the number of rows a coordinate may meet.
-/

namespace SemigroupLimits

noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {I A : Type*}

def head (a : A) (x : Fin n → A) : Fin (n+1) → A :=
  Fin.cons (α := fun _ => A) a x

@[simp] theorem head_zero (a : A) (x : Fin n → A) : head a x 0 = a :=
  Fin.cons_zero _ _

@[simp] theorem head_succ (a : A) (x : Fin n → A) (k : Fin n) :
    head a x k.succ = x k := Fin.cons_succ _ _ _

variable [Fintype I] [Fintype A]

theorem sum_head {M : Type*} [AddCommMonoid M] (F : (Fin (n+1) → A) → M) :
    ∑ x, F x = ∑ a, ∑ x, F (head a x) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => A)).sum_comp F, Fintype.sum_prod_type]
  rfl

def mass (d : A) (U : Fin n → Prop) (f : (Fin n → A) → ℝ) : ℝ :=
  ∑ x, if ∀ k, ¬U k → x k = d then f x ^ 2 else 0

theorem mass_nonneg (d : A) (U : Fin n → Prop) (f : (Fin n → A) → ℝ) :
    0 ≤ mass d U f := by
  apply sum_nonneg
  intro x _
  split
  · exact sq_nonneg _
  · exact le_rfl

def collapse (d : A) (U : Fin (n+1) → Prop) (f : (Fin (n+1) → A) → ℝ)
    (x : Fin n → A) : ℝ :=
  columnNorm d (U 0) (fun a => f (head a x))

theorem collapse_mass (d : A) (U : Fin (n+1) → Prop) (f : (Fin (n+1) → A) → ℝ) :
    mass d (fun k => U k.succ) (collapse d U f) = mass d U f := by
  rw [mass, mass, sum_head, sum_comm]
  apply sum_congr rfl
  intro x _
  rw [collapse, columnNorm_sq]
  by_cases h : ∀ k : Fin n, ¬U k.succ → x k = d
  · rw [if_pos h]
    apply sum_congr rfl
    intro a _
    simp [Fin.forall_fin_succ, and_iff_left h]
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro a _
    simp [Fin.forall_fin_succ, h]

def Sees (U : Fin n → Prop) (f : (Fin n → A) → ℝ) : Prop :=
  ∀ x y, (∀ k, U k → x k = y k) → f x = f y

theorem Sees.collapse {U : Fin (n+1) → Prop} {f : (Fin (n+1) → A) → ℝ}
    (h : Sees U f) (d : A) :
    Sees (fun k => U k.succ) (collapse d U f) := by
  intro x y hx
  apply congrArg (columnNorm d (U 0))
  funext a
  apply h
  intro k hk
  cases k using Fin.cases with
  | zero => simp
  | succ j => exact hx j hk

theorem contract_column (d : A) (U : I → Fin (n+1) → Prop)
    (F : I → (Fin (n+1) → A) → ℝ)
    (hd : ∀ i, Sees (U i) (F i)) (hp : ∀ i x, 0 ≤ F i x)
    (h : ∃ p q, p ≠ q ∧ U p 0 ∧ U q 0) (x : Fin n → A) :
    ∑ a, ∏ i, F i (head a x) ≤ ∏ i, collapse d (U i) (F i) x := by
  obtain ⟨p, q, h₁, h₂, h₃⟩ := h
  refine two_rows (fun i a => F i (head a x)) _ (fun i _ => hp i _)
    (fun _ => Real.sqrt_nonneg _) ?_ h₁ (columnNorm_hit d h₂ _) (columnNorm_hit d h₃ _)
  intro i a
  apply columnNorm_bound d (fun b => F i (head b x)) (fun _ => hp i _)
  intro hi b
  apply hd
  intro k hk
  cases k using Fin.cases with
  | zero => exact (hi hk).elim
  | succ j => rfl

theorem incidence_sum (d : A) (U : I → Fin n → Prop) (F : I → (Fin n → A) → ℝ)
    (hd : ∀ i, Sees (U i) (F i)) (hp : ∀ i x, 0 ≤ F i x)
    (h : ∀ k, ∃ p q, p ≠ q ∧ U p k ∧ U q k) :
    ∑ x, ∏ i, F i x ≤ ∏ i, √(mass d (U i) (F i)) := by
  induction n with
  | zero =>
    have hz : ∀ f : (Fin 0 → A) → ℝ, ∑ x, f x = f Fin.elim0 :=
      fun f => Fintype.sum_unique f
    rw [hz]
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    rw [mass, hz, if_pos (by intro k; exact Fin.elim0 k), Real.sqrt_sq (hp _ _)]
  | succ n ih =>
    rw [sum_head, sum_comm]
    have ha := ih (fun i k => U i k.succ) (fun i => collapse d (U i) (F i))
      (fun i => (hd i).collapse d) (fun _ _ => Real.sqrt_nonneg _) (fun k => h k.succ)
    simp_rw [collapse_mass] at ha
    exact (sum_le_sum (fun x _ => contract_column d U F hd hp (h 0) x)).trans ha

end
end SemigroupLimits
