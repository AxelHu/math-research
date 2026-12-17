import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Conditional list decoding: the state can store the full history, current
clock, given calendar and final target. No independence between levels
and no bound on the sizes of the label fibres is required here.
-/

noncomputable section
open Finset
open scoped Classical
namespace MultiplicativeConvolutions

variable {S A B : Type*} [Fintype A]
variable (wt : S → A → ℝ) (label : S → A → B) (step : S → A → S)
  (allowed : S → Finset B) (budget : ℝ)

def price (s : S) (b : B) : ℝ :=
  ∑ a, if label s a = b then wt s a else 0

theorem price_nonneg (h : ∀ s a, 0 ≤ wt s a) (s : S) (b : B) :
    0 ≤ price wt label s b := by
  refine sum_nonneg fun a _ => ?_
  split
  · exact h s a
  · exact le_rfl

/-- Total normalized weight for one specified list of labels. -/
theorem list_charge (s : S) (L : Finset B) :
    (∑ a, if label s a ∈ L then wt s a / price wt label s (label s a) else 0)
      ≤ L.card := by
  have hm (a : A) :
      (if label s a ∈ L then wt s a / price wt label s (label s a) else 0) =
       ∑ b ∈ L, if label s a = b then wt s a / price wt label s b else 0 := by
    simp
  simp_rw [hm]
  rw [sum_comm]
  calc
    _ ≤ ∑ _b ∈ L, (1 : ℝ) := by
      refine sum_le_sum fun b _ => ?_
      have hx (a : A) :
          (if label s a = b then wt s a / price wt label s b else 0) =
          (if label s a = b then wt s a else 0) / price wt label s b := by
        split <;> simp
      simp_rw [hx, div_eq_mul_inv, ← sum_mul]
      change price wt label s b * (price wt label s b)⁻¹ ≤ 1
      rw [← div_eq_mul_inv]
      by_cases hb : price wt label s b = 0
      · simp [hb]
      · exact (div_self hb).le
    _ = _ := by simp

/-- Mass of hit paths whose accumulated product of inverse prices,
each divided by the list budget, is at least 1/q.
The parameter q is updated along the path. -/
def retained : ℕ → S → ℝ → ℝ
  | 0, _, q => if 1 ≤ q then 1 else 0
  | n+1, s, q =>
      ∑ a, if label s a ∈ allowed s then
             wt s a * retained n (step s a) (q / (budget * price wt label s (label s a)))
           else 0

theorem retained_le (h : ∀ s a, 0 ≤ wt s a) (hb : 0 < budget)
    (hl : ∀ s, ((allowed s).card : ℝ) ≤ budget) (n : ℕ)
    (s : S) {q : ℝ} (hq : 0 ≤ q) :
    retained wt label step allowed budget n s q ≤ q := by
  induction n generalizing s q with
  | zero =>
    rw [retained]
    split
    · assumption
    · exact hq
  | succ n ih =>
    rw [retained]
    calc
      _ ≤ (q / budget) *
          ∑ a, if label s a ∈ allowed s then wt s a / price wt label s (label s a) else 0 := by
        rw [mul_sum]
        refine sum_le_sum fun a _ => ?_
        split
        · have hp := price_nonneg wt label h s (label s a)
          have hh := ih (step s a) (div_nonneg hq (mul_nonneg hb.le hp))
          refine (mul_le_mul_of_nonneg_left hh (h s a)).trans ?_
          simp only [div_eq_mul_inv, mul_inv_rev]
          exact le_of_eq (by ac_rfl)
        · simp
      _ ≤ q / budget * budget := mul_le_mul_of_nonneg_left
          ((list_charge wt label s (allowed s)).trans (hl s)) (div_nonneg hq hb.le)
      _ = q := div_mul_cancel₀ q hb.ne'

end MultiplicativeConvolutions
