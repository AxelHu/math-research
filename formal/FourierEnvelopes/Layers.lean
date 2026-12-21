import FourierEnvelopes.Weak
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Stability of the weak square budget under separated products

The old nonconstant coefficients are indexed by B. New frequencies
are indexed by A times the old spectrum with its constant term added.
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B] {K : ℝ} {a : A → ℂ} {b : B → ℂ}

def withOne (b : B → ℂ) (j : Option B) : ℂ := j.elim 1 b

theorem Weak.adjoin (hb : Weak b K) : Weak (FourierEnvelopes.withOne b) (1 + K) := by
  intro t ht
  rw [count_sum, Fintype.sum_option]
  change t * ((if t < ‖(1 : ℂ)‖^2 then 1 else 0) + ∑ i, if t < ‖b i‖^2 then 1 else 0)
    ≤ 1 + K
  rw [← count_sum, norm_one, one_pow, mul_add]
  split <;> linarith [hb t ht]

def layer (a : A → ℂ) (b : B → ℂ) (p : A × Option B) : ℂ :=
  a p.1 * withOne b p.2

def combined (a : A → ℂ) (b : B → ℂ) : B ⊕ (A × Option B) → ℂ :=
  Sum.elim b (layer a b)

theorem combined_count (a : A → ℂ) (b : B → ℂ) (t : ℝ) :
    count (combined a b) t = count b t + count (layer a b) t := by
  simp only [count_sum, Fintype.sum_sum_type, combined, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem Weak.extend (hb : Weak b K) (hb' : ∀ j, ‖b j‖ ≤ 1)
    (ha : ∀ i, Fintype.card B * ‖a i‖^2 ≤ K/2) (hL : Weak (layer a b) (K/2)) :
    Weak (combined a b) K := by
  intro t ht
  rw [combined_count, mul_add]
  by_cases h : ∃ p, t < ‖layer a b p‖^2
  · obtain ⟨⟨i,j⟩, hp⟩ := h
    have hj : ‖withOne b j‖ ≤ 1 := by
      cases j with
      | none => simp [withOne]
      | some j => exact hb' j
    have hle : t ≤ ‖a i‖^2 := by
      refine hp.le.trans ?_
      rw [layer, norm_mul, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hj)
    have hcount : count b t ≤ Fintype.card B := Nat.cast_le.mpr (card_le_univ _)
    have hold := (mul_le_mul hcount hle ht.le (Nat.cast_nonneg _)).trans (ha i)
    linarith [hL t ht]
  · push Not at h
    have hzero : count (layer a b) t = 0 := by
      rw [count_sum]
      exact sum_eq_zero fun j _ => if_neg (not_lt.mpr (h j))
    rw [hzero, mul_zero, add_zero]
    exact hb t ht

theorem Weak.extend_energy (hb : Weak b K) (hb' : ∀ j, ‖b j‖ ≤ 1)
    (ha : ∀ i, Fintype.card B * ‖a i‖^2 ≤ K/2)
    (he : (1+K) * ∑ i, ‖a i‖^2 ≤ K/2) :
    Weak (combined a b) K := by
  apply hb.extend hb' ha
  exact fun t ht => (hb.adjoin.products a t ht).trans he

end
end FourierEnvelopes
