import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite sums of shifted entropy differences

The first and last blocks may overlap. No hypothesis on the final
time relative to the shift is used in the cancellation.
-/

noncomputable section

namespace DistinctPressure.Scale

open Finset

theorem shift_sum (f : ℕ → ℝ) (s p : ℕ) :
    ∑ i ∈ range p, (f (i + s) - f i) =
      ∑ i ∈ range s, (f (p + i) - f i) := by
  have h := sum_range_add f s p
  rw [Nat.add_comm s p, sum_range_add f p s] at h
  rw [sum_sub_distrib, sum_sub_distrib]
  simp_rw [Nat.add_comm _ s]
  linarith only [h]

theorem shift_le (f : ℕ → ℝ) (s p : ℕ) {a b : ℝ}
    (hs : ∀ i < s, a ≤ f i) (hp : ∀ i < s, f (p + i) ≤ b) :
    ∑ i ∈ range p, (f (i + s) - f i) ≤ s * (b - a) := by
  rw [shift_sum]
  calc
    _ ≤ ∑ _ ∈ range s, (b - a) := by
      exact sum_le_sum fun i hi => sub_le_sub (hp i (mem_range.mp hi)) (hs i (mem_range.mp hi))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem shift_ge (f : ℕ → ℝ) (s p : ℕ) {a b : ℝ}
    (hs : ∀ i < s, f i ≤ a) (hp : ∀ i < s, b ≤ f (p + i)) :
    s * (b - a) ≤ ∑ i ∈ range p, (f (i + s) - f i) := by
  rw [shift_sum]
  calc
    _ = ∑ _ ∈ range s, (b - a) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
      exact sum_le_sum fun i hi => sub_le_sub (hp i (mem_range.mp hi)) (hs i (mem_range.mp hi))

/-- The additive cost falls by a factor four at each doubled logarithmic scale. -/
theorem quadratic_cost (w : ℕ → ℝ) (s p : ℕ) {u : ℝ}
    (h0 : ∀ i, 0 ≤ w i) (hu : ∀ i < s, w i ≤ u)
    (hd : ∀ i, w (i + s) = w i / 4) :
    ∑ i ∈ range p, w i ≤ s * (4 * u / 3) := by
  have h := shift_ge w s p hu (b := 0) (fun i _ => h0 (p + i))
  simp_rw [hd, div_eq_mul_inv] at h
  rw [sum_sub_distrib, ← sum_mul] at h
  linarith only [h]

/-- A comparison with a one-step excess in the observation scale.
The count of strict refinements is controlled by the increase in a bounded
potential R. This allows atomic probabilities of arbitrarily small size. -/
theorem finite_comparison (A B R w : ℕ → ℝ) (s p : ℕ)
    {a b u v c e r z : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (ha : ∀ i < s + 1, a ≤ A i) (hb : ∀ i < s + 1, A (p + i) ≤ b)
    (hu : ∀ i < s, B i ≤ u) (hv : ∀ i < s, v ≤ B (p + i))
    (hr : ∀ i, 0 ≤ R i) (hr' : ∀ i, R i ≤ r)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i < s, w i ≤ z)
    (hd : ∀ i, w (i + s) = w i / 4)
    (h : ∀ i < p, B (i + s) - B i ≤ c * (A (i + (s + 1)) - A i) +
      w i + e * (R (i + s) - R i)) :
    s * (v - u) ≤ c * ((s : ℝ) + 1) * (b - a) + s * (4 * z / 3 + e * r) := by
  have hsum := sum_le_sum (s := range p) (fun i hi => h i (mem_range.mp hi))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have h₁ := shift_ge B s p hu hv
  have h₂ := mul_le_mul_of_nonneg_left (shift_le A (s + 1) p ha hb) hc
  have h₃ := mul_le_mul_of_nonneg_left
    (shift_le R s p (fun i _ => hr i) (fun i _ => hr' (p + i))) he
  have h₄ := quadratic_cost w s p hw hz hd
  rw [Nat.cast_add, Nat.cast_one] at h₂
  linarith only [hsum, h₁, h₂, h₃, h₄]

end DistinctPressure.Scale
