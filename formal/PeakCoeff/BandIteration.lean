import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential upper and lower envelopes for a signed multiplicative
recursion with a decaying error floor. No positivity is needed upstairs. -/

namespace PeakCoeff

open Finset Real

theorem exp_minorant {x : ℝ} (hx : -(1/2:ℝ) ≤ x) :
    exp (x - 2*x^2) ≤ 1 + x := by
  have hp : 0 < 1 + x := by linarith
  rw [← Real.le_log_iff_exp_le hp]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h1 : (1+x)⁻¹ ≤ 1 - x + 2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  linarith

/-- At each point the error floor can be included in the upper potential.
For the lower bound a single initial inequality makes the orbit positive. -/
theorem band_iteration (g e w : ℕ → ℝ) {A δ r : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hA : 2*δ ≤ A)
    (ha : A ≤ 1/4) (hg : r ≤ 1-2*A)
    (hw : ∀ j, |w j| ≤ A) (he : ∀ j, 0 ≤ e j)
    (hf : ∀ j, e (j+1) = r*e j)
    (hb : ∀ j, |g (j+1)-(1+w j)*g j| ≤ δ*(|g j|+e j)) (n : ℕ) :
    (|g n|+e n ≤ exp ((∑ j ∈ range n, w j) + n*δ) * (|g 0|+e 0)) ∧
    (e 0 ≤ g 0 → e n ≤ g n ∧
      exp ((∑ j ∈ range n, w j) - n*(2*δ+8*A^2)) * g 0 ≤ g n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hW := abs_le.mp (hw n)
    have hpos : 0 ≤ 1+w n := by linarith
    have hhi : |g (n+1)|+e (n+1) ≤ exp (w n+δ) * (|g n|+e n) := by
      have h₁ := abs_add_le (g (n+1)-(1+w n)*g n) ((1+w n)*g n)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg hpos] at h₁
      have h₂ := mul_le_mul_of_nonneg_right
        (show r ≤ 1+w n by linarith) (he n)
      have h₃ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (w n+δ))
        (add_nonneg (abs_nonneg (g n)) (he n))
      rw [hf]
      linarith only [h₁, h₂, h₃, hb n]
    rw [sum_range_succ, Nat.cast_succ]
    constructor
    · refine (hhi.trans (mul_le_mul_of_nonneg_left ih.1 (Real.exp_pos _).le)).trans_eq ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · intro h0
      obtain ⟨hstep,hprod⟩ := ih.2 h0
      have hp := (he n).trans hstep
      have hlo : (1+w n-2*δ)*g n ≤ g (n+1) := by
        have h := (abs_le.mp (hb n)).1
        rw [abs_of_nonneg hp] at h
        linarith only [h, mul_le_mul_of_nonneg_left hstep hd]
      constructor
      · rw [hf]
        exact (mul_le_mul_of_nonneg_left hstep hr).trans
          ((mul_le_mul_of_nonneg_right (by linarith : r ≤ 1+w n-2*δ) hp).trans hlo)
      · have hsq : (w n-2*δ)^2 ≤ (2*A)^2 := by
          apply sq_le_sq'
          · linarith
          · linarith
        have hx : exp (w n-(2*δ+8*A^2)) ≤ 1+w n-2*δ := by
          have hl := exp_minorant (show -(1/2:ℝ) ≤ w n-2*δ by linarith)
          rw [show 1+w n-2*δ=1+(w n-2*δ) by ring]
          apply le_trans _ hl
          exact Real.exp_le_exp.mpr (by linarith)
        refine le_trans ?_ ((mul_le_mul_of_nonneg_right hx hp).trans hlo)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
        rw [← mul_assoc, ← Real.exp_add]
        apply le_of_eq
        congr 2
        ring

end PeakCoeff
