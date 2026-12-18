import ConditionalPowers.GaussianPower
import ConditionalPowers.GaussianAtomic

/-! The actual Lebesgue frequency-ball bound from the small-ball mass
cap of the convolution of the unweighted prefix law. -/
noncomputable section
namespace ConditionalPowers.GaussianCap

open MeasureTheory Metric PowerExpansion GaussianPairs GaussianPower GaussianMajorant
open DyadicEnergy GaussianAtomic
open scoped ENNReal NNReal
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem sum_powerWeight (p : I → ℝ) (n : ℕ) :
    (∑ v : Fin n → I, powerWeight p v) = (∑ i, p i)^n := by
  unfold powerWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) i => p i)]
  simp

set_option maxHeartbeats 3000000 in
theorem ball_energy_small_ball_cap {b R : ℝ} (hb : 0<b) {r : ℝ≥0} (hr : 0<r)
    (p : I → ℝ) (hp : ∀ i, 0≤p i) (hp1 : ∑ i,p i ≤ 1)
    (f : I → ℂ) (hf : ∀ i, ‖f i‖≤1) (Z : I → V) (n : ℕ) (A : ℝ≥0∞)
    (hCap : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
      (powerPosition Z) (closedBall z r) ≤ A) :
    ENNReal.ofReal (∫ ξ in closedBall (0:V) R, ‖(∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n‖^2) ≤
      ENNReal.ofReal (Real.exp (b*R^2)) *
        (ENNReal.ofReal (strength b (Module.finrank ℝ V)) *
          (ENNReal.ofReal (3^Module.finrank ℝ V)*A) *
         (1 - ENNReal.ofReal (Real.exp (-Real.pi^2*(r:ℝ)^2/b)) *
           ENNReal.ofReal (2^Module.finrank ℝ V))⁻¹) := by
  let W (v : Fin n → I) := powerWeight p v
  let P (v : Fin n → I) := ENNReal.ofReal (W v)
  have hW (v : Fin n → I) : 0≤W v := Finset.prod_nonneg fun j _ => hp (v j)
  have hP : ∑ v,P v ≤ 1 := by
    unfold P W
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hW v),sum_powerWeight,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (Finset.sum_nonneg fun i _ => hp i) hp1)
  have hBound := gaussian_atomic_energy P (powerPosition Z) hr hb A hP hCap
  refine (ENNReal.ofReal_le_ofReal (gaussian_ball_power_energy hb p hp f hf Z n)).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply mul_le_mul_right _ _
  change ENNReal.ofReal (∑ v : Fin n → I, ∑ w : Fin n → I,
    W v*W w*kernel b (powerPosition Z v) (powerPosition Z w)) ≤ _
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (hW v) (hW w)) (kernel_nonneg hb _ _))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg
      (mul_nonneg (hW _) (hW w)) (kernel_nonneg hb _ _)),
    ENNReal.ofReal_mul (mul_nonneg (hW _) (hW _)),ENNReal.ofReal_mul (hW _)]
  exact hBound

end ConditionalPowers.GaussianCap
