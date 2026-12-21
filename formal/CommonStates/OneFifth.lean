import CommonStates.TwoCut

/-!
# The first nontrivial threshold

A nonconstant common state forces a centered weak second moment
of at least 1/5. The second cutoff is 2 + sqrt 5. Together with
the mismatch cost at height one this gives the exact constant.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
variable [MeasurableSingletonClass S]

namespace Density

private theorem arithmetic_fifth {p C : ℝ}
    (hp : p ≤ 1 / 2) (hsmall : (1 - p) ^ 2 ≤ 4 * C)
    (hlarge : p - p ^ 2 ≤ p ^ 2 +
      (2 + Real.sqrt 5 - 1) * (C - 2 * p * (1 - p)) + C / (2 + Real.sqrt 5)) :
    1 / 5 ≤ C := by
  let z := Real.sqrt 5
  have hz : z ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hz0 : 2 < z := by
    have h : 0 ≤ z := Real.sqrt_nonneg _
    nlinarith
  have hinv : (2 + z)⁻¹ = z - 2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  change _ ≤ p ^ 2 + (2 + z - 1) * (C - 2 * p * (1 - p)) + C / (2 + z) at hlarge
  rw [div_eq_mul_inv, hinv] at hlarge
  by_contra! hC
  let p₀ := 1 - 2 * z / 5
  have hstep : p₀ < p := by
    change 1 - 2 * z / 5 < p
    nlinarith
  have hcrit : (2 * (2 + z) - 1) * p₀ - 2 * (2 + z) * p₀ ^ 2 =
      (2 * z - 1) / 5 := by
    dsimp [p₀]
    have hzero : (2 * z - 1) * (z ^ 2 - 5) = 0 := by rw [hz, sub_self, mul_zero]
    linarith only [hzero]
  have hpos : 0 < 2 * (2 + z) * (1 - p - p₀) - 1 := by
    have hb : p₀ < 1 / 5 := by dsimp [p₀]; linarith
    nlinarith
  have hgap := mul_pos (sub_pos.mpr hstep) hpos
  have hstrict := mul_lt_mul_of_pos_left hC (show 0 < 2 * z - 1 by linarith)
  linarith only [hcrit, hstrict, hgap, hlarge]

variable {e : Experiment Ω S} (d : Density e)

theorem one_fifth_of_small_atom {C : ℝ} (h : d.CenteredTail C) (s : S)
    (hs : 0 < e.mass s) (hp : e.mass s ≤ 1 / 2) : 1 / 5 ≤ C :=
  arithmetic_fifth hp (d.centered_state_sq h s hs)
    (d.centered_two_cutoffs h s (show 1 ≤ 2 + Real.sqrt 5 by
      linarith [Real.sqrt_nonneg 5]))

theorem subsingleton_below_fifth {C : ℝ} (hC : C < 1 / 5) (h : d.CenteredTail C) :
    e.positive.Subsingleton := by
  classical
  have hmajor (s : S) (hs : s ∈ e.positive) : 1 / 2 < e.mass s :=
    lt_of_not_ge fun hp => hC.not_ge (d.one_fifth_of_small_atom h s hs hp)
  intro s hs t ht
  by_contra hst
  have hb := e.mass_sum_le_one {s, t}
  rw [Finset.sum_pair hst] at hb
  linarith [hmajor _ hs, hmajor _ ht]

theorem one_fifth_of_distinct {C : ℝ} (h : d.CenteredTail C)
    {s t : S} (hs : 0 < e.mass s) (ht : 0 < e.mass t) (hst : s ≠ t) :
    1 / 5 ≤ C := by
  by_contra! hC
  exact hst (d.subsingleton_below_fifth hC h hs ht)

end Density

end CommonStates
