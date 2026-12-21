import SemigroupLimits.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent draws from a finite frequency law

The support is a finite label set. Frequencies can be real so that
the threshold B/q is literal, without integer-rounding conventions.
-/

namespace SemigroupLimits

noncomputable section
open Finset

structure RowLaw (A : Type*) [Fintype A] where
  w : A → ℝ
  weight_nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace RowLaw

variable {A : Type*} [Fintype A]

def draws (p : RowLaw A) (k : A → ℝ) : ℕ → (ℝ → ℝ) → ℝ :=
  Nat.rec (motive := fun _ => (ℝ → ℝ) → ℝ)
    (fun F => F 0)
    (fun _ D F => ∑ i, p.w i * D (fun x => F (k i + x)))

variable (p : RowLaw A) (k : A → ℝ)

theorem draws_zero (F : ℝ → ℝ) : p.draws k 0 F = F 0 := rfl

theorem draws_succ (n : ℕ) (F : ℝ → ℝ) :
    p.draws k (n+1) F = ∑ i, p.w i * p.draws k n (fun x => F (k i+x)) := rfl

theorem draws_sum (n : ℕ) (F : ℝ → ℝ) :
    p.draws k n F =
      ∑ x : Fin n → A, (∏ i, p.w (x i)) * F (∑ i, k (x i)) := by
  induction n generalizing F with
  | zero =>
    rw [Fintype.sum_unique]
    simp [draws_zero]
  | succ n ih =>
    rw [draws_succ, sum_head]
    apply sum_congr rfl
    intro i _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro x _
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]

theorem draws_const (n : ℕ) (r : ℝ) : p.draws k n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp_rw [draws_succ, ih, ← sum_mul, p.total, one_mul]

theorem draws_mono (n : ℕ) {F G : ℝ → ℝ} (h : ∀ x, F x ≤ G x) :
    p.draws k n F ≤ p.draws k n G := by
  simp only [draws_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _)
    (prod_nonneg fun _ _ => p.weight_nonneg _)

theorem draws_add (n : ℕ) (F G : ℝ → ℝ) :
    p.draws k n (fun t => F t + G t) = p.draws k n F + p.draws k n G := by
  simp only [draws_sum, mul_add, sum_add_distrib]

theorem draws_mul (n : ℕ) (c : ℝ) (F : ℝ → ℝ) :
    p.draws k n (fun t => c * F t) = c * p.draws k n F := by
  simp only [draws_sum, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem draws_append (m n : ℕ) (F : ℝ → ℝ) :
    p.draws k (m+n) F = p.draws k m (fun x => p.draws k n (fun y => F (x+y))) := by
  induction m generalizing F with
  | zero => simp [draws_zero]
  | succ m ih =>
    rw [Nat.succ_add, draws_succ, draws_succ]
    apply sum_congr rfl
    intro i _
    rw [ih]
    simp only [add_assoc]

theorem draws_comm (m n : ℕ) (F : ℝ → ℝ → ℝ) :
    p.draws k m (fun x => p.draws k n (F x)) =
      p.draws k n (fun y => p.draws k m (fun x => F x y)) := by
  simp only [draws_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  exact mul_left_comm _ _ _

end RowLaw
end
end SemigroupLimits
