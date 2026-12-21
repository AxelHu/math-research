import TrialitySlices.Scales

/-!
# Testing against a smoothed singular measure

The approximation error and the norm of the smoothing are geometric
inputs. The result of the dyadic layer estimate is passed as an energy
bound. The lemma below keeps track of the square root loss and the
scaling between the two frequencies.
-/

namespace TrialitySlices

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F]

noncomputable def cost (L b : ℝ) : ℝ :=
  L + L * Real.sqrt (2 * L ^ 3 * shellFactor b)

theorem cost_nonneg {L : ℝ} (hL : 0 ≤ L) (b : ℝ) : 0 ≤ cost L b :=
  add_nonneg hL (mul_nonneg hL (Real.sqrt_nonneg _))

private theorem energy_sqrt {u : F} {L B S b : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hS : 0 < S) (hb : b < 2)
    (energy : ‖u‖ ^ 2 ≤ L * B * (L * (2 * (L * B)) * S ^ (1 - b) * shellFactor b)) :
    ‖u‖ ≤ B * Real.sqrt (2 * L ^ 3 * shellFactor b) * S ^ ((1 - b) / 2) := by
  have hs : (S ^ ((1 - b) / 2)) ^ 2 = S ^ (1 - b) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hS.le]
    congr 1
    ring
  have hfac := shellFactor_pos hb
  have he : (B * Real.sqrt (2 * L ^ 3 * shellFactor b) * S ^ ((1 - b) / 2)) ^ 2 =
      L * B * (L * (2 * (L * B)) * S ^ (1 - b) * shellFactor b) := by
    rw [mul_pow, mul_pow, hs, Real.sq_sqrt (by positivity)]
    ring
  rw [← he] at energy
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity :
    0 ≤ B * Real.sqrt (2 * L ^ 3 * shellFactor b) * S ^ ((1 - b) / 2))] using
    Real.sqrt_le_sqrt energy

private theorem frequency_gain {S α p x : ℝ} {n : ℕ} (hS : 1 ≤ S)
    (hR : S ^ (1 + 1 / p) = (2 : ℝ) ^ n)
    (hx : x ≤ -α * (1 + 1 / p)) :
    S ^ x ≤ ((2 : ℝ) ^ (-α)) ^ n := by
  apply (Real.rpow_le_rpow_of_exponent_le hS hx).trans
  rw [mul_comm, Real.rpow_mul (zero_le_one.trans hS), hR,
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (↑n : ℝ),
    Real.rpow_mul_natCast (by norm_num)]

variable [InnerProductSpace ℝ F]

/-- Bound on a smoothed increment, in the original dyadic frequency. -/
theorem smoothed_gain {p τ α D S b B L x : ℝ} {n m : ℕ} {u ψ : F}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hS : 1 ≤ S)
    (hR : S ^ (1 + 1 / p) = (2 : ℝ) ^ n)
    (hb : b < 2)
    (hexp : (1 - b + (1 + τ) * (6 - D)) / 2 ≤ -α * (1 + 1 / p))
    (herr : 1 - m * τ ≤ -α * (1 + 1 / p))
    (energy : ‖u‖ ^ 2 ≤ L * B * (L * (2 * (L * B)) * S ^ (1 - b) * shellFactor b))
    (smooth : ‖ψ‖ ≤ L * S ^ ((1 + τ) * (6 - D) / 2))
    (approximation : |x - ⟪u, ψ⟫| ≤ L * B * S ^ (1 - m * τ)) :
    |x| ≤ cost L b * ((2 : ℝ) ^ (-α)) ^ n * B := by
  have hs := zero_lt_one.trans_le hS
  have he := energy_sqrt hL hB hs hb energy
  have hm := frequency_gain hS hR herr
  have hp := frequency_gain hS hR hexp
  have hmain : |⟪u, ψ⟫| ≤ B * Real.sqrt (2 * L ^ 3 * shellFactor b) * L *
      ((2 : ℝ) ^ (-α)) ^ n := by
    apply (abs_real_inner_le_norm u ψ).trans
    apply (mul_le_mul he smooth (norm_nonneg _) ((norm_nonneg _).trans he)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity :
      0 ≤ B * Real.sqrt (2 * L ^ 3 * shellFactor b) * L))
    rw [add_div, Real.rpow_add hs]
    exact le_of_eq (by ring)
  apply (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub x ⟪u, ψ⟫).trans approximation)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hm (mul_nonneg hL hB)) hmain).trans
  unfold cost
  exact le_of_eq (by ring)

end TrialitySlices
