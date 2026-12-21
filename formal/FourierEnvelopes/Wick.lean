import FourierEnvelopes.Costs
import FourierEnvelopes.Inclusion
import Mathlib.Tactic.Positivity

/-!
# Uniform approximation by the partial-pairing polynomial

The coefficient functions may absorb characters at an arbitrary point of
the circle. No cancellation estimate on their sums is needed.
-/

namespace FourierEnvelopes

noncomputable section
open Finset SemigroupLimits
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
variable {k : A → ℤ} {v : J → A → ℂ} {R : Finset ℚ}
variable {S : Set ℤ} {n : ℕ} {δ B : ℝ}

def wick (d : A) (k : A → ℤ) (v : J → A → ℂ) : ℂ :=
  ∑ E : Finset (Finset J) with Pairing E,
     (-1 : ℂ)^E.card * ((∏ e ∈ E, activeSum d k v {e}) * unpaired v E)

def errorConstant (J : Type*) [Fintype J] (R : Finset ℚ) : ℝ :=
  Fintype.card (Finset (Finset J)) * (Fintype.card (Table J R) : ℝ)

theorem unpaired_bound (E : Finset (Finset J))
    (hB : 1 ≤ B) (hs : ∀ i, ‖∑ a, v i a‖ ≤ B) :
    ‖unpaired v E‖ ≤ B^Fintype.card J := by
  rw [unpaired, norm_prod]
  calc
    _ ≤ ∏ _i ∈ univ \ touched E, B :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hs i)
    _ = B^(univ \ touched E).card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ hB (card_le_univ _)

theorem intersection_bound (d : A) (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : Fintype.card J ≤ n) (hk : ∀ a, k a ∈ S) (hn : ∀ a, k a ≠ 0)
    (hi : Function.Injective k) (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) (hδ : 0 ≤ δ)
    (hm : ∀ i a, ‖v i a‖ ≤ δ) (hB : 1 ≤ B) (hs : ∀ i, ‖∑ a, v i a‖ ≤ B)
    {E : Finset (Finset J)} (hbad : ¬Pairing E) :
    ‖intersection k v E‖ ≤ Fintype.card (Table J R) * δ * B^Fintype.card J := by
  rw [intersection_eq d, norm_mul]
  apply mul_le_mul _ (unpaired_bound E hB hs) (norm_nonneg _) (by positivity)
  unfold activeSum restricted
  rw [← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_prod]
  exact total_cost d hR h₀ hsize hk hn hi hv hδ hm hbad

/-- Pointwise transfer with an explicit constant independent of the alphabet. -/
theorem wick_bound (d : A) (hR : Ratios n S R) (h₀ : 0 ∈ S)
    (hsize : Fintype.card J ≤ n) (hk : ∀ a, k a ∈ S) (hn : ∀ a, k a ≠ 0)
    (hi : Function.Injective k) (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1) (hδ : 0 ≤ δ)
    (hm : ∀ i a, ‖v i a‖ ≤ δ) (hB : 1 ≤ B) (hs : ∀ i, ‖∑ a, v i a‖ ≤ B) :
    ‖lifted k v - wick d k v‖ ≤ errorConstant J R * δ * B^Fintype.card J := by
  rw [inclusion hn, wick, sum_filter, ← sum_sub_distrib]
  let C := Fintype.card (Table J R) * δ * B^Fintype.card J
  have hC : 0 ≤ C := by
    have hB' : 0 ≤ B := zero_le_one.trans hB
    unfold C
    positivity
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _E : Finset (Finset J), C := by
      refine sum_le_sum fun E _ => ?_
      by_cases h : Pairing E
      · rw [if_pos h, intersection_eq d, pairing_value _ _ _ _ h, sub_self, norm_zero]
        exact hC
      · rw [if_neg h, sub_zero, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact intersection_bound d hR h₀ hsize hk hn hi hv hδ hm hB hs h
    _ = _ := by simp [C, errorConstant, mul_assoc]

end
end FourierEnvelopes
