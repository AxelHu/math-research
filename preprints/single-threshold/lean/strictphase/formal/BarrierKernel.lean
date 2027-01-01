import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section
namespace FlagRecovery.Barrier
open Finset

/-- A possibly infinite state space with a finite set of choices at each step. -/
structure Chain (S I : Type*) [Fintype I] where
  move : S → I → S
  p : S → I → ℝ
  nonneg : ∀ s i, 0 ≤ p s i
  total : ∀ s, ∑ i, p s i = 1

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- Conditional expectation after one step. -/
def step (f : S → ℝ) (s : S) : ℝ := ∑ i, P.p s i * f (P.move s i)

def atTime (f : S → ℝ) : ℕ → S → ℝ
  | 0 => f
  | n + 1 => P.step (atTime f n)

theorem time_zero (f : S → ℝ) : P.atTime f 0 = f := rfl

theorem time_succ (f : S → ℝ) (n : ℕ) :
    P.atTime f (n+1) = P.step (P.atTime f n) := rfl

theorem step_mono {f g : S → ℝ} {s : S}
    (h : ∀ i, f (P.move s i) ≤ g (P.move s i)) : P.step f s ≤ P.step g s :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg _ _)

theorem step_const (a : ℝ) (s : S) : P.step (fun _ => a) s = a := by
  rw [step, ← sum_mul, P.total, one_mul]

theorem step_smul (a : ℝ) (f : S → ℝ) (s : S) :
    P.step (fun t => a * f t) s = a * P.step f s := by
  unfold step
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem step_add (f g : S → ℝ) (s : S) :
    P.step (fun t => f t + g t) s = P.step f s + P.step g s := by
  simp only [step, mul_add, sum_add_distrib]

theorem step_sub (f g : S → ℝ) (s : S) :
    P.step (fun t => f t - g t) s = P.step f s - P.step g s := by
  simp only [step, mul_sub, sum_sub_distrib]

theorem step_sum {ι : Type*} (T : Finset ι) (f : ι → S → ℝ) (s : S) :
    P.step (fun t => ∑ j ∈ T, f j t) s = ∑ j ∈ T, P.step (f j) s := by
  simp only [step, mul_sum]
  rw [sum_comm]

theorem time_const (a : ℝ) (n : ℕ) (s : S) :
    P.atTime (fun _ => a) n s = a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [time_succ, funext ih, step_const]

theorem time_smul (a : ℝ) (f : S → ℝ) (n : ℕ) :
    P.atTime (fun t => a * f t) n = fun s => a * P.atTime f n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [time_succ, ih, step_smul, time_succ]

theorem time_add (f g : S → ℝ) (n : ℕ) :
    P.atTime (fun t => f t + g t) n = fun s => P.atTime f n s + P.atTime g n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [time_succ, ih, step_add, time_succ, time_succ]

theorem time_sub (f g : S → ℝ) (n : ℕ) :
    P.atTime (fun t => f t - g t) n = fun s => P.atTime f n s - P.atTime g n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [time_succ, ih, step_sub, time_succ, time_succ]

/-- The occupation sum up to time n, stopping before the first nonpositive height.
    In particular it is zero if the starting height is nonpositive. -/
def killed (H f : S → ℝ) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n+1 => fun s => if 0 < H s then f s + P.step (killed H f n) s else 0

theorem killed_mono (H : S → ℝ) {f g : S → ℝ}
    (hfg : ∀ s, 0 < H s → f s ≤ g s) (n : ℕ) (s : S) :
    P.killed H f n s ≤ P.killed H g n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [killed]
    split
    · exact add_le_add (hfg s ‹_›) (P.step_mono fun _ => ih _)
    · exact le_rfl

theorem killed_smul (H f : S → ℝ) (a : ℝ) (n : ℕ) :
    P.killed H (fun t => a * f t) n = fun s => a * P.killed H f n s := by
  induction n with
  | zero => simp [killed]
  | succ n ih =>
    funext s
    simp only [killed, ih]
    split
    · rw [step_smul, mul_add]
    · rw [mul_zero]

end Chain
end FlagRecovery.Barrier
