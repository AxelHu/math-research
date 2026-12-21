import FourierEnvelopes.Weak
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-modulus rows at the weak square endpoint

The sum of the n largest moduli is bounded by twice the square root
of n times the weak square constant. The proof needs neither sorting
nor a logarithmic loss.
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {A : Type*} [Fintype A] {a : A → ℂ} {K : ℝ}

theorem Weak.smallest (h : Weak a K) (hK : 0 ≤ K)
    {s : Finset A} {i : A} (hi : i ∈ s) (hm : ∀ j ∈ s, ‖a i‖ ≤ ‖a j‖) :
    (s.card : ℝ) * ‖a i‖^2 ≤ K := by
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, hi⟩)
  by_contra! hbad
  have hl : K / s.card < ‖a i‖^2 :=
    (div_lt_iff₀ hn).mpr (by rw [mul_comm]; exact hbad)
  obtain ⟨t, ht, ht'⟩ := exists_between hl
  have hp : 0 < t := (div_nonneg hK hn.le).trans_lt ht
  have he : (s.card : ℝ) ≤ count a t := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,
      ht'.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hm j hj) _)⟩
  exact (not_le_of_gt ((div_lt_iff₀ hn).mp ht))
    ((mul_le_mul_of_nonneg_left he hp.le).trans (h t hp))

theorem weak_step {n m y : ℝ} (hn : 0 < n) (hK : 0 ≤ K)
    (hm : n*m^2 ≤ K) (hy : y^2 ≤ 4*(n-1)*K) :
    (m+y)^2 ≤ 4*n*K := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*n by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*(2*n+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*n+1 by positivity)
  linarith only [h₁, h₂, sq_nonneg (y-2*n*m), hK]

theorem Weak.sum_norm (h : Weak a K) (hK : 0 ≤ K) (s : Finset A) :
    (∑ i ∈ s, ‖a i‖)^2 ≤ 4*s.card*K := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨i, hi, hm⟩ := s.exists_min_image (fun i => ‖a i‖) hne
    have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
    rw [← add_sum_erase _ _ hi]
    apply weak_step hn hK (h.smallest hK hi hm)
    have he := ih (s.erase i) (erase_ssubset hi)
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr hne), Nat.cast_one] at he
    exact he

theorem Weak.flat_sum (h : Weak a K) (hK : 0 ≤ K) {v : A → ℂ} {δ : ℝ}
    (s : Finset A) (hv : ∀ i ∈ s, ‖v i‖ ≤ δ) :
    ‖∑ i ∈ s, v i * a i‖^2 ≤ δ^2 * (4*s.card*K) := by
  have hh : ‖∑ i ∈ s, v i * a i‖ ≤ δ * ∑ i ∈ s, ‖a i‖ := by
    rw [mul_sum]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun i hi => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hv i hi) (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (h.sum_norm hK s) (sq_nonneg _)

end
end FourierEnvelopes
