import VariationTests.Geometric

/-! Changing from locations to digit times. Decay at bounded separation
of locations, together with a uniform bound on long averages, gives
decay at bounded separation of the times. No global mixing is assumed. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {b j i k l : ℕ} {C a : ℝ}

def envelope (b : ℕ) (C a : ℝ) := (C + 1 / (1 - a)) / b

theorem envelope_nonneg (b : ℕ) (hC : 0 ≤ C) (ha : a < 1) : 0 ≤ envelope b C a := by
  have h := sub_pos.mpr ha
  unfold envelope
  positivity

theorem power_envelope (hb : 0 < b) (hC : 0 ≤ C) (ha : 0 ≤ a) (h1 : a < 1) :
    a ^ b ≤ envelope b C a := by
  unfold envelope
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b), mul_comm]
  have h : (b : ℝ) * a ^ b ≤ ∑ k ∈ range b, a ^ k := by
    have hs : (∑ _k ∈ range b, a ^ b) ≤ ∑ k ∈ range b, a ^ k := by
      refine sum_le_sum fun k hk => ?_
      exact pow_le_pow_of_le_one ha h1.le (mem_range.mp hk).le
    simpa only [sum_const, card_range, nsmul_eq_mul] using hs
  exact (h.trans (geom_cap b ha h1)).trans (le_add_of_nonneg_left hC)

theorem shift_envelope {z : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (h1 : a < 1) (ht : lag (i+k) (j+l) < b)
    (low : lag i j ≤ 2*b → z ≤ C / b * a ^ (3*(lag i j+k+l)))
    (high : z ≤ a ^ (3*(k+l))) :
    z ≤ envelope b C a * a ^ lag (i+k) (j+l) * a ^ k * a ^ l := by
  rw [mul_assoc, mul_assoc, ← pow_add a k l, ← pow_add]
  by_cases he : k + l ≤ b
  · have hin : lag i j ≤ 2*b := by
      unfold lag at *
      omega
    refine (low hin).trans (mul_le_mul ?_ ?_ (pow_nonneg ha _) (envelope_nonneg b hC h1))
    · unfold envelope
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
        (one_div_nonneg.mpr (sub_nonneg.mpr h1.le))) (Nat.cast_nonneg _)
    · apply pow_le_pow_of_le_one ha h1.le
      unfold lag at *
      omega
  · refine high.trans ?_
    calc
      _ ≤ a ^ (b + (lag (i+k) (j+l) + (k+l))) := by
        apply pow_le_pow_of_le_one ha h1.le
        omega
      _ ≤ _ := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (power_envelope hb hC ha h1) (pow_nonneg ha _)

end VariationTests
