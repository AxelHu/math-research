import PNQuadratic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The interval estimate across the last digit -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

/-- The break at u = 1 corresponds to intervals of length 1/(QL). -/
theorem power_cross {u s₀ s₁ : ℝ} (hu : 0 < u)
    (hl : s₀ ≤ s₁) (hr : s₁ ≤ 1) : min (u ^ s₀) u ≤ u ^ s₁ := by
  rcases le_total 1 u with h|h
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le h hl)
  · apply (min_le_right _ _).trans
    simpa using Real.rpow_le_rpow_of_exponent_ge hu h hr

/-- A packet mass per cell scaled by (Q L^s₀) has the two small
interval bounds. Trading some of the free prefix for a better exponent
gives a strict power margin. -/
theorem crossover {Q l A M s₀ s₁ : ℝ} (hQ : 1 ≤ Q) (hl : 0 < l)
    (hs : s₀ ≤ s₁) (ht : s₁ ≤ 1)
    (h1 : Q*(Q^(A-1))^s₀*M ≤ (l*Q^A)^s₀)
    (h2 : Q*(Q^(A-1))^s₀*M ≤ l*Q^A) :
    M ≤ l^s₁ * Q^(s₁-1+(A-1)*(s₁-s₀)) := by
  have hp : 0 < Q := by linarith
  have p := Real.rpow_pos_of_pos hp A
  have u := (le_min h1 h2).trans (power_cross (mul_pos hl p) hs ht)
  have q : 0 < Q*(Q^(A-1))^s₀ := by positivity
  apply le_of_mul_le_mul_left _ q
  refine u.trans_eq ?_
  rw [Real.mul_rpow hl.le p.le, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  let x := s₁-1+(A-1)*(s₁-s₀)
  calc
    _ = l^s₁ * Q^((1+(A-1)*s₀)+x) := by
      have eq : A*s₁ = (1+(A-1)*s₀)+x := by
        unfold x
        ring
      rw [eq]
    _ = _ := by
      rw [Real.rpow_add hp, Real.rpow_add hp,Real.rpow_one]
      unfold x
      ring

end Normality
