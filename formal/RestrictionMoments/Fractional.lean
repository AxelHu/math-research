import RestrictionMoments.Bins
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Real exponents and the high-degree collision estimate
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E]

def realPowerSum (g : E → ℝ) (w : E → ℝ) (v : ℝ) :=
  ∑ t ∈ univ.image g, mass g w t ^ v

theorem sum_mass (g : E → ℝ) (w : E → ℝ) :
    (∑ t ∈ univ.image g, mass g w t) = ∑ e, w e :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem g hi) w

private theorem scalar_bound {z v : ℝ} {q : ℕ} (hz : 0 ≤ z)
    (h₁ : 1 ≤ v) (h₂ : v ≤ (q : ℝ) + 1) :
    z^v ≤ z + z^(q+1) := by
  rcases lt_or_eq_of_le hz with h | h
  · rcases le_total z 1 with h' | h'
    · calc
        z^v ≤ z^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h h' h₁
        _ = z := Real.rpow_one _
        _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hz _)
    · calc
        z^v ≤ z^((q : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le h' h₂
        _ = z^(q+1) := by rw [← Nat.cast_add_one, Real.rpow_natCast]
        _ ≤ _ := le_add_of_nonneg_left hz
  · subst z
    rw [Real.zero_rpow (by linarith), zero_add, zero_pow (Nat.succ_ne_zero _)]

theorem scaled_powerSum {w : E → ℝ} {v t : ℝ} {q : ℕ}
    (hw : ∀ e, 0 ≤ w e) (g : E → ℝ) (ht : 0 ≤ t)
    (h₁ : 1 ≤ v) (h₂ : v ≤ (q : ℝ) + 1) :
    t^v * realPowerSum g w v ≤
       t * (∑ e, w e) + t^(q+1) * powerSum g w (q+1) := by
  rw [← sum_mass g w]
  unfold realPowerSum powerSum
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi : 0 ≤ mass g w i := sum_nonneg fun e _ => hw e
  rw [← Real.mul_rpow ht hi, ← mul_pow]
  exact scalar_bound (mul_nonneg ht hi) h₁ h₂

namespace Ensemble

variable {x : E → Space J} {w : E → ℝ} {A B : Finset ℝ} {M T v : ℝ}

theorem normalized (p : Ensemble A x w T M) (hB : 0 < B.card)
    (hT : 0 < T) (hp : M * B.card ≤ T) {q : ℕ}
    (h₁ : 1 ≤ v) (h₂ : v ≤ (q : ℝ) + 1) :
    (B.card / T : ℝ)^v * (∑ u : J → B, realPowerSum (index x (sample u)) w v) ≤
       (Fintype.card (J → B) : ℝ) * B.card * (1 + ((A.card : ℝ)^q + 1)^q) := by
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
  let z := (B.card : ℝ) / T
  have hz : 0 < z := div_pos hb hT
  rw [mul_sum]
  refine (sum_le_sum fun u _ => scaled_powerSum p.nonneg (index x (sample u))
    hz.le h₁ h₂).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p.total hz.le)
      (Nat.cast_nonneg (α := ℝ) _))
    (mul_le_mul_of_nonneg_left (p.small_weights hB hp q)
      (pow_nonneg hz.le _))).trans
  unfold z
  rw [div_pow]
  apply le_of_eq
  field_simp
  ring

theorem high_degree (p : Ensemble A x w T M) (hB : 0 < B.card)
    (hT : 0 < T) (hp : M * B.card ≤ T) {q : ℕ}
    (h₁ : 1 ≤ v) (h₂ : v ≤ (q : ℝ) + 1) :
    (∑ u : J → B, realPowerSum (index x (sample u)) w v) ≤
      (Fintype.card (J → B) : ℝ) *
        ((1 + ((A.card : ℝ)^q + 1)^q) * (B.card : ℝ)^(1-v) * T^v) := by
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (div_pos hb hT) v)).mp
  apply (p.normalized hB hT hp h₁ h₂).trans
  rw [Real.div_rpow hb.le hT.le, Real.rpow_sub hb, Real.rpow_one]
  have ht := Real.rpow_pos_of_pos hT v
  have hc := Real.rpow_pos_of_pos hb v
  apply le_of_eq
  field_simp

end Ensemble

end
end RestrictionMoments
