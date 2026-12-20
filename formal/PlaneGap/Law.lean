import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Expectations under finite laws, including zero weights. -/

noncomputable section

namespace PlaneGap

open Finset Real

structure Law (A : Type*) [Fintype A] where
  p : A → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Law

variable {A : Type*} [Fintype A]

def avg (P : Law A) (f : A → ℝ) : ℝ := ∑ a, P.p a * f a

theorem avg_const (P : Law A) (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, P.total, one_mul]

theorem avg_mono (P : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    P.avg f ≤ P.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

theorem avg_nonneg (P : Law A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ P.avg f :=
  sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (h a)

theorem avg_add (P : Law A) (f g : A → ℝ) :
    P.avg (fun a => f a + g a) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (P : Law A) (f g : A → ℝ) :
    P.avg (fun a => f a - g a) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (P : Law A) (c : ℝ) (f : A → ℝ) :
    P.avg (fun a => c * f a) = c * P.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum (P : Law A) {ι : Type*} (s : Finset ι) (f : A → ι → ℝ) :
    P.avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, P.avg (fun a => f a i) := by
  simp only [avg, mul_sum]
  exact sum_comm

end Law

/-- A sequence of refining observations. -/
structure View (A B : Type*) where
  obs : ℕ → A → B
  initial : ∀ a b, obs 0 a = obs 0 b
  refines : ∀ {i j}, i ≤ j → ∀ {a b}, obs j a = obs j b → obs i a = obs i b

variable {A B : Type*}

/-- A real variable that can be read from the current observation. -/
def View.reads (F : View A B) (i : ℕ) (f : A → ℝ) : Prop :=
  ∀ {a b}, F.obs i a = F.obs i b → f a = f b

theorem View.reads.later {F : View A B} {i j : ℕ} {f : A → ℝ}
    (hf : F.reads i f) (hij : i ≤ j) : F.reads j f :=
  fun hab => hf (F.refines hij hab)

/-- The supermartingale inequality in nonnegative test functions. -/
structure Super [Fintype A] (P : Law A) (F : View A B) (x : ℕ → A → ℝ) : Prop where
  visible : ∀ i, F.reads i (x i)
  test : ∀ {i j : ℕ}, i ≤ j → ∀ w : A → ℝ, F.reads i w → (∀ a, 0 ≤ w a) →
    P.avg (fun a => w a * (x j a - x i a)) ≤ 0

end PlaneGap
