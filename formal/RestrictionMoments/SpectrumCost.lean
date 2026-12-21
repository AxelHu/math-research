import RestrictionMoments.Lorentz
import RestrictionMoments.Schedule

/-!
# Paying the spectrum of a power using only the sampler's Lorentz bound
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory Real SemigroupLimits

variable {μ : Measure Point} [IsProbabilityMeasure μ] {K ρ : ℝ}

def samplerCost (ρ K : ℝ) := 1 + exp 1 * (3 : ℝ)^ρ * K

theorem samplerCost_pos (ρ : ℝ) (hK : 0 ≤ K) : 0 < samplerCost ρ K := by
  unfold samplerCost
  positivity

theorem Lorentz.spectral (h : Lorentz μ ρ K) (hK : 0 ≤ K) (hr : 0 ≤ ρ)
    {M : ℕ} (hM : 1 ≤ log (M : ℝ)) :
    SpectrumBound μ M (samplerCost ρ K * (log M)^ρ) := by
  intro s hs
  let m := ⌈log M⌉₊
  have hm : log M ≤ (m : ℝ) := Nat.le_ceil _
  have hpos : 0 < (M : ℝ) := by
    by_contra! hh
    have hh' := le_antisymm hh (Nat.cast_nonneg M)
    rw [hh', log_zero] at hM
    linarith
  have hl : (s.card : ℝ) * exp (-(m : ℝ)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    exact (Nat.cast_le.mpr hs).trans ((log_le_iff_le_exp hpos).mp hm)
  have hu : ((m+1 : ℕ) : ℝ) ≤ 3 * log M := by
    rw [Nat.cast_add_one]
    have hup : (m : ℝ) < log M + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans hM)
    linarith
  have he := (h.sum_bound hK s (m+1)).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) hu hr) hK)
  rw [mul_rpow (by norm_num) (zero_le_one.trans hM)] at he
  apply (coefficient_layers s m).trans
  apply (add_le_add (hl.trans (one_le_rpow hM hr))
    (mul_le_mul_of_nonneg_left he (exp_pos 1).le)).trans
  unfold samplerCost
  exact le_of_eq (by ring)

theorem log_power {N n : ℕ} (hN : 1 ≤ log (2 * (N : ℝ))) (hn : 0 < n) :
    1 ≤ log (((2*N)^n : ℕ) : ℝ) ∧
      log (log (((2*N)^n : ℕ) : ℝ)) = scale N + log n := by
  push_cast
  rw [log_pow]
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨one_le_mul_of_one_le_of_one_le hp hN, ?_⟩
  rw [log_mul (by positivity) (zero_lt_one.trans_le hN).ne', add_comm]
  rfl

theorem Lorentz.power_spectrum (h : Lorentz μ ρ K) (hK : 0 ≤ K) (hr : 0 ≤ ρ)
    {N n : ℕ} (hN : 1 ≤ log (2 * (N : ℝ))) (hn : 0 < n) :
    SpectrumBound μ ((2*N)^n)
      (exp (ρ * scale N + log (samplerCost ρ K) + ρ * log n)) := by
  obtain ⟨h₁,h₂⟩ := log_power hN hn
  have he := h.spectral hK hr h₁
  rw [show ρ * scale N + log (samplerCost ρ K) + ρ * log n =
      log (samplerCost ρ K) + (scale N + log n) * ρ by ring,
      exp_add, exp_log (samplerCost_pos ρ hK), ← h₂,
      ← rpow_def_of_pos (zero_lt_one.trans_le h₁)]
  exact he

end
end RestrictionMoments
