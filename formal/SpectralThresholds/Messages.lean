import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Information versus code length with arbitrary private randomization. -/

noncomputable section
namespace SpectralThresholds
open Finset

/-- Negative log mass. This auxiliary definition is used only for positive p. -/
def information (p : ℝ) : ℝ := -Real.log p

lemma information_excess {p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : information q + t < information p) : p ≤ Real.exp (-t) * q := by
  rw [← Real.exp_log hp, ← Real.exp_log hq, ← Real.exp_add]
  apply (Real.exp_le_exp).mpr
  unfold information at h
  linarith only [h]

variable {A M : Type*} [Fintype A] [Fintype M]

/-- The decoder is deterministic for fixed public times. The law w can arise
from any stochastic encoder, given those times. -/
theorem information_tail [DecidableEq A]
    (p : A → ℝ) (q : M → ℝ) (w : M → A → ℝ) (D : M → A)
    (hp : ∀ x, 0 < p x) (hq : ∀ m, 0 < q m) (hqsum : ∑ m, q m = 1)
    (hw : ∀ m x, 0 ≤ w m x) (hx : ∀ x, ∑ m, w m x = p x)
    (t : ℝ) :
    (∑ m, ∑ x, if information (q m) + t < information (p x) then w m x else 0) ≤
      (∑ m, ∑ x, if x = D m then 0 else w m x) + Real.exp (-t) := by
  have bound (m) (x) : (if information (q m) + t < information (p x) then w m x else 0) ≤
      (if x = D m then 0 else w m x) + (if x = D m then Real.exp (-t) * q m else 0) := by
    have hwx : w m x ≤ p x := by
      rw [← hx x]
      exact single_le_sum (f := fun i => w i x) (fun i _ => hw i x) (mem_univ m)
    by_cases h : x = D m
    · rw [if_pos h, if_pos h, zero_add]
      split
      · exact hwx.trans (information_excess (hp x) (hq m) ‹_›)
      · exact mul_nonneg (Real.exp_pos _).le (hq m).le
    · rw [if_neg h, if_neg h, add_zero]
      split
      · exact le_rfl
      · exact hw m x
  have ha := sum_le_sum (s := univ) (fun m _ =>
    sum_le_sum (s := univ) (fun x _ => bound m x))
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum, hqsum, mul_one] using ha

end SpectralThresholds
