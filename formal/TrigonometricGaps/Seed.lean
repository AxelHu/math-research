import TrigonometricGaps.SeedFactors

/-!
# The polynomial for the terminal block

The formula used on the whole line is a polynomial in the unit phase
times a single negative wave. The quotient of real functions is used
only on the open interval. The surviving factor gives both endpoint
zeros directly.
-/

noncomputable section
open Polynomial Real Set
open TrigonometricGaps.Exchange

namespace TrigonometricGaps.Grid

namespace Seed

variable {N k : ℕ} {H : ℂ[X]}

private theorem wave_nat (j : ℕ) (x : ℝ) : wave j x = cis x ^ j := by
  rw [cis_pow]
  unfold wave pole cis
  push_cast
  congr 1
  ring

private theorem shift (N k : ℕ) (x : ℝ) :
    wave (-(N : ℝ)) x * cis x ^ len N k = wave ((k : ℝ) + 1) x := by
  rw [← wave_nat, ← wave_add]
  congr 1
  unfold len
  push_cast
  ring

private theorem side (hdeg : H.natDegree < N - k) (m : ℝ) (c : ℂ)
    (hm : ∀ j : ℕ, j < N - k → |m + (j : ℝ)| ∈ terminal N k) :
    Band (terminal N k) (fun x => c * wave m x * H.eval (cis x)) := by
  have hb := Band.sum (Finset.range (N - k))
    (fun j x => c * H.coeff j * wave (m + (j : ℝ)) x)
    (fun j hj => Band.term _ _ (hm j (Finset.mem_range.mp hj)))
  convert hb using 1
  funext x
  rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [wave_add, wave_nat]
  ring

/-- A global expression. The factor `1 + ε z^L` is not divided out. -/
def value (N k : ℕ) (H : ℂ[X]) (x : ℝ) : ℂ :=
  2 ^ k * wave (-(N : ℝ)) x * (1 + (sign N k : ℂ) * cis x ^ len N k) * H.eval (cis x)

theorem band (hdeg : H.natDegree < N - k) : Band (terminal N k) (value N k H) := by
  have hneg := side hdeg (-(N : ℝ)) (2 ^ k) (by
    intro j hj
    refine ⟨N - j, by omega, by omega, ?_⟩
    have hlt : (j : ℝ) < N := by exact_mod_cast (show j < N by omega)
    rw [abs_of_neg (by linarith), Nat.cast_sub (by omega)]
    ring)
  have hpos := side hdeg ((k : ℝ) + 1) (2 ^ k * (sign N k : ℂ)) (by
    intro j hj
    refine ⟨k + 1 + j, by omega, by omega, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    push_cast
    rfl)
  convert hneg.add hpos using 1
  funext x
  unfold value
  rw [← shift N k x]
  ring

private theorem sign_sq_complex (N k : ℕ) : (sign N k : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, sign_sq, Complex.ofReal_one]

/-- The two equal root sets in the numerator are used for separate purposes.
One copy cancels the denominator and one copy forces the endpoint zeros. -/
private theorem numerator (N k : ℕ) (x : ℝ) :
    2 * cis x ^ len N k * ((1 + sign N k * cos ((len N k : ℝ) * x) : ℝ) : ℂ) =
      (1 + (sign N k : ℂ) * cis x ^ len N k) *
        (cis x ^ len N k + (sign N k : ℂ)) := by
  have hcos (t : ℝ) : 2 * cis t * (cos t : ℂ) = cis t ^ 2 + 1 := by
    linear_combination -cis t * cis_sum t + cis_mul_neg t
  rw [cis_pow, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
  linear_combination (sign N k : ℂ) * hcos ((len N k : ℝ) * x) -
    cis ((len N k : ℝ) * x) * sign_sq_complex N k

theorem value_mul_denom (x : ℝ)
    (hquot : (2 * cis x) ^ (k + 1) * (denom N k x : ℂ) * H.eval (cis x) =
      cis x ^ len N k + (sign N k : ℂ)) :
    value N k H x * (denom N k x : ℂ) =
      ((1 + sign N k * cos ((len N k : ℝ) * x) : ℝ) : ℂ) := by
  have hz : cis x ≠ 0 := Complex.exp_ne_zero _
  have hw : wave (-(N : ℝ)) x * cis x ^ len N k = cis x ^ (k + 1) := by
    rw [shift, ← wave_nat, Nat.cast_add, Nat.cast_one]
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (pow_ne_zero (len N k) hz))
  rw [numerator, ← hquot, mul_pow (2 : ℂ), pow_succ (2 : ℂ), ← hw]
  unfold value
  ring

theorem value_zero_of_num_zero {x : ℝ}
    (hz : 1 + sign N k * cos ((len N k : ℝ) * x) = 0) : value N k H x = 0 := by
  have hp := numerator N k x
  rw [hz, Complex.ofReal_zero, mul_zero, eq_comm] at hp
  have hv : 1 + (sign N k : ℂ) * cis x ^ len N k = 0 := by
    rcases mul_eq_zero.mp hp with h | h
    · exact h
    · rw [eq_neg_of_add_eq_zero_left h, mul_neg, ← sq, sign_sq_complex, add_neg_cancel]
  simp only [value, hv, mul_zero, zero_mul]

end Seed

/-- The terminal polynomial of Section 6. Both endpoints are genuine
zeros of this globally defined band function. -/
theorem terminal_seed {N k : ℕ} (h : k < N) :
    ∃ Q, Band (terminal N k) Q ∧
      (∀ x ∈ Ioo (-radius N k) (radius N k),
        Q x = (((1 + sign N k * Real.cos ((len N k : ℝ) * x)) / denom N k x : ℝ) : ℂ)) ∧
      (∀ x ∈ Icc (-radius N k) (radius N k),
        0 ≤ (Q x).re ∧ ((Q x).re = 0 ↔ atNode N k x)) := by
  obtain ⟨H, hdeg, hquot⟩ := Seed.quotient h
  have hformula (x : ℝ) (hx : x ∈ Ioo (-radius N k) (radius N k)) :
      Seed.value N k H x =
        (((1 + sign N k * cos ((len N k : ℝ) * x)) / denom N k x : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (Seed.denom_pos h hx).ne')]
    exact Seed.value_mul_denom x (hquot x)
  refine ⟨Seed.value N k H, Seed.band hdeg, hformula, ?_⟩
  intro x hx
  by_cases hn : atNode N k x
  · rw [Seed.value_zero_of_num_zero ((Seed.num_zero_iff h hx).mpr hn)]
    simp [hn]
  · have hi := Seed.interior_of_not_node N k hx hn
    have hp := (Seed.num_nonneg h x).lt_of_ne (Ne.symm (mt (Seed.num_zero_iff h hx).mp hn))
    have hq := div_pos hp (Seed.denom_pos h hi)
    rw [hformula x hi, Complex.ofReal_re]
    exact ⟨hq.le, iff_of_false hq.ne' hn⟩

end TrigonometricGaps.Grid
