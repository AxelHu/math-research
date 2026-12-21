import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! Derivatives at one of a finite real power sum and its negative natural logarithm. -/
noncomputable section
open Filter
open scoped Topology

namespace SmoothDissonance.EntropySlope

variable {I : Type*} [Fintype I]

/-- The full power sum, including zero masses. Exponents are real. -/
def powerSum (m : I → ℝ) (p : ℝ) : ℝ := ∑ i, (m i) ^ p

/-- Finite Shannon entropy, in nats. -/
def entropy (m : I → ℝ) : ℝ := -(∑ i, m i * Real.log (m i))

private theorem mass_hasDerivAt {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun p : ℝ => x ^ p) (x * Real.log x) 1 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp only [zero_mul]
    apply (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with p hp
    exact Real.zero_rpow hp.ne'
  · simpa [mul_comm] using (hasDerivAt_id (1 : ℝ)).const_rpow h

theorem powerSum_hasDerivAt (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) :
    HasDerivAt (powerSum m) (∑ i, m i * Real.log (m i)) 1 := by
  exact HasDerivAt.fun_sum (fun i _ => mass_hasDerivAt (hm i))

theorem negLog_hasDerivAt (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) :
    HasDerivAt (fun p => -Real.log (powerSum m p)) (entropy m) 1 := by
  have hA : powerSum m 1 = 1 := by simpa [powerSum] using h1
  simpa [hA, entropy] using ((powerSum_hasDerivAt m hm).log (by simp [hA])).neg

/-- Every exponent sufficiently close to one from above satisfies the exponential bound. -/
theorem eventually_powerSum_le_exp (m : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (h1 : ∑ i, m i = 1) {s : ℝ} (hs : s < entropy m) :
    ∀ᶠ p in 𝓝[>] (1 : ℝ), powerSum m p ≤ Real.exp (-(p - 1) * s) := by
  have hA : powerSum m 1 = 1 := by simpa [powerSum] using h1
  have hlt : (∑ i, m i * Real.log (m i)) < -s := by
    unfold entropy at hs
    linarith
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp (powerSum_hasDerivAt m hm)).2
  filter_upwards [hlim.eventually_lt_const hlt, self_mem_nhdsWithin] with p h hp
  change 1 < p at hp
  rw [slope_def_field, hA] at h
  have hh := (div_lt_iff₀ (sub_pos.mpr hp)).mp h
  exact le_trans (by linarith : powerSum m p ≤ -(p - 1) * s + 1)
    (Real.add_one_le_exp _)

end SmoothDissonance.EntropySlope
