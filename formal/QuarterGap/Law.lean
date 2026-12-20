import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite laws on their positive support, with natural logarithms. -/

noncomputable section

namespace QuarterGap

open Finset Real

structure Law (A : Type*) [Fintype A] where
  p : A → ℝ
  pos : ∀ a, 0 < p a
  total : ∑ a, p a = 1

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B]

def avg (P : Law A) (f : A → ℝ) : ℝ := ∑ a, P.p a * f a

theorem avg_const (P : Law A) (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, P.total, one_mul]

theorem avg_mono (P : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    P.avg f ≤ P.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.pos a).le

theorem avg_nonneg (P : Law A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ P.avg f :=
  sum_nonneg fun a _ => mul_nonneg (P.pos a).le (h a)

theorem avg_add (P : Law A) (f g : A → ℝ) :
    P.avg (fun a => f a + g a) = P.avg f + P.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (P : Law A) (f g : A → ℝ) :
    P.avg (fun a => f a - g a) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_neg (P : Law A) (f : A → ℝ) :
    P.avg (fun a => - f a) = -P.avg f := by
  simp only [avg,mul_neg,sum_neg_distrib]

theorem avg_mul (P : Law A) (c : ℝ) (f : A → ℝ) :
    P.avg (fun a => c * f a) = c * P.avg f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_div (P : Law A) (f : A → ℝ) (c : ℝ) :
    P.avg (fun a => f a / c) = P.avg f / c := by
  simp only [avg, div_eq_mul_inv,← mul_assoc,← sum_mul]

theorem avg_swap (P : Law A) (M : Law B) (f : A → B → ℝ) :
    P.avg (fun a => M.avg (f a)) = M.avg (fun b => P.avg (fun a => f a b)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum (P : Law A) {ι : Type*} (s : Finset ι) (f : A → ι → ℝ) :
    P.avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, P.avg (fun a => f a i) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem log_bound (P : Law A) {f : A → ℝ} (hf : ∀ a, 0 < f a) {b : ℝ}
    (hb : 0 < b) (hu : P.avg f ≤ b) : P.avg (fun a => log (f a)) ≤ log b := by
  have h (a) : log (f a) - log b ≤ f a / b - 1 := by
    rw [← log_div (hf a).ne' hb.ne']
    exact log_le_sub_one_of_pos (div_pos (hf a) hb)
  have hl := P.avg_mono h
  rw [avg_sub,avg_sub,avg_const,avg_const,avg_div] at hl
  linarith [div_le_one_of_le₀ hu hb.le]

end Law

end QuarterGap
