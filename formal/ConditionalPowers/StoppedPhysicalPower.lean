import ConditionalPowers.ConditionalCellEstimate
import Mathlib.Tactic
noncomputable section
open scoped ENNReal
namespace ConditionalPowers.StoppedPhysicalPower

/-- A single fixed cell enlargement suffices. The square root costs the
second factor two in the Fourier exponent. The constants here do not
depend on the number of cells or words, or on the scale. -/
theorem rate {β : ℝ} (hβ : 0<β) (C K D : ℝ≥0∞) (hC : C<∞) (hK : K<∞) (hD : D<∞) :
    let c := min 1 (β/4)
    0<c ∧ ∃ H : ℝ≥0∞,H<∞ ∧ ∀ M : ℝ,1≤M →
      C*ENNReal.ofReal ((1+M)⁻¹)+(K*(D*ENNReal.ofReal (M^(-β/2))))^(1/2:ℝ) ≤ H*ENNReal.ofReal (M^(-c)) := by
  intro c
  have hc : 0<c := lt_min (by norm_num) (by positivity)
  refine ⟨hc,C+(K*D)^(1/2:ℝ),ENNReal.add_lt_top.mpr ⟨hC,ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top hK hD).ne⟩,?_⟩
  intro M hM
  have hMp : 0<M := by linarith
  have h1 : (1+M)⁻¹ ≤ M^(-c) := by
    calc
      _ ≤ M⁻¹ := inv_anti₀ hMp (by linarith)
      _ = M^(-1:ℝ) := (Real.rpow_neg_one M).symm
      _ ≤ M^(-c) := Real.rpow_le_rpow_of_exponent_le hM (neg_le_neg (min_le_left _ _))
  have h2 : (ENNReal.ofReal (M^(-β/2)))^(1/2:ℝ) ≤ ENNReal.ofReal (M^(-c)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hMp.le _) (by norm_num),←Real.rpow_mul hMp.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hM (by
      have he := min_le_right (1:ℝ) (β/4)
      change -β/2*(1/2) ≤ -min 1 (β/4)
      linarith))
  rw [←mul_assoc K D,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),add_mul]
  exact add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _) (mul_le_mul_right h2 _)

#print axioms rate
end ConditionalPowers.StoppedPhysicalPower
