import ConditionalPowers.BallCover
import ConditionalPowers.DyadicEnergy
import ConditionalPowers.GaussianMajorant

/-! The positive Gaussian energy at a fixed frequency scale is controlled
by the mass cap of the corresponding physical balls. -/
noncomputable section
namespace ConditionalPowers.GaussianAtomic

open MeasureTheory Metric BallCover DyadicEnergy GaussianMajorant
open scoped ENNReal NNReal
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem dyadic_cap (μ : Measure V) {r : ℝ≥0} (hr : 0<r) (A : ℝ≥0∞)
    (hA : ∀ z, μ (closedBall z r) ≤ A) (z : V) (n : ℕ) :
    μ (closedBall z ((r:ℝ)*(2:ℝ)^n)) ≤
      (ENNReal.ofReal (3^Module.finrank ℝ V)*A) *
        (ENNReal.ofReal (2^Module.finrank ℝ V))^n := by
  let d := Module.finrank ℝ V
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hPow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hL : 1 + 2*((r:ℝ)*(2:ℝ)^n)/r ≤ 3*(2:ℝ)^n := by
    have hEq : 2*((r:ℝ)*(2:ℝ)^n)/r = 2*(2:ℝ)^n := by field_simp
    rw [hEq]
    linarith
  have hBase : 0 ≤ 1 + 2*((r:ℝ)*(2:ℝ)^n)/r := by positivity
  refine (measure_closedBall_enlarge μ z _ (by positivity) r hr A hA).trans ?_
  change ENNReal.ofReal ((1 + 2*((r:ℝ)*(2:ℝ)^n)/r)^d) * A ≤ _
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hBase hL d)) A).trans_eq ?_
  rw [mul_pow,ENNReal.ofReal_mul (by positivity : (0:ℝ)≤3^d),← pow_mul,
    Nat.mul_comm n d,pow_mul,ENNReal.ofReal_pow (by positivity : (0:ℝ)≤2^d)]
  ac_rfl

/-- The ball cap is imposed on the actual atomic law, including
multiple tuples at exactly the same point. -/
theorem gaussian_atomic_energy (p : I → ℝ≥0∞) (Z : I → V)
    {r : ℝ≥0} (hr : 0<r) {b : ℝ} (hb : 0<b) (A : ℝ≥0∞)
    (hProb : ∑ i,p i ≤ 1) (hA : ∀ z, atomic p Z (closedBall z r) ≤ A) :
    ∑ i, ∑ j, p i*p j*ENNReal.ofReal (kernel b (Z i) (Z j)) ≤
      ENNReal.ofReal (strength b (Module.finrank ℝ V)) *
        (ENNReal.ofReal (3^Module.finrank ℝ V)*A) *
      (1 - ENNReal.ofReal (Real.exp (-Real.pi^2*(r:ℝ)^2/b)) *
        ENNReal.ofReal (2^Module.finrank ℝ V))⁻¹ := by
  apply atomic_pair_energy p Z (fun z x => ENNReal.ofReal (kernel b z x))
    (r := (r:ℝ)) (by exact_mod_cast hr) hProb
  · exact dyadic_cap (atomic p Z) hr A hA
  · exact fun z x => ENNReal.ofReal_le_ofReal (kernel_bounded hb z x)
  · intro z n x hx
    have hR : 0<(r:ℝ) := by exact_mod_cast hr
    refine (ENNReal.ofReal_le_ofReal (kernel_dyadic hb hR z x n hx)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by unfold strength; positivity),ENNReal.ofReal_pow (Real.exp_nonneg _)]

end ConditionalPowers.GaussianAtomic
