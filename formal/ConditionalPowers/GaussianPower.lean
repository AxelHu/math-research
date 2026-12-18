import ConditionalPowers.GaussianMajorant
import ConditionalPowers.GaussianPairs
import ConditionalPowers.FourierPowerEnergy

/-! A positive Gaussian frequency majorant reduces the actual
weighted Fourier power to the collision-aware Gaussian pair energy. -/
noncomputable section
namespace ConditionalPowers.GaussianPower

open MeasureTheory GaussianMajorant GaussianPairs FourierPowerEnergy PowerExpansion
open scoped RealInnerProductSpace FourierTransform
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem norm_integral_wave_pair {b : ℝ} (hb : 0<b) (u v : V) :
    ‖∫ ξ, wave ξ u * (starRingEnd ℂ) (wave ξ v) ∂weightedVolume b‖ = kernel b u v := by
  rw [integral_wave_pair]
  change ‖(𝓕 (fun ξ : V => (weight b ξ : ℂ)) (u-v))‖ = _
  rw [fourier_weight_eq_kernel hb,Complex.norm_real,Real.norm_of_nonneg (kernel_nonneg hb _ _)]

set_option maxHeartbeats 3000000 in
theorem gaussian_power_energy {b : ℝ} (hb : 0<b)
    (p : I → ℝ) (hp : ∀ i, 0≤p i) (f : I → ℂ) (hf : ∀ i, ‖f i‖≤1)
    (Z : I → V) (n : ℕ) :
    (∫ ξ, ‖(∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n‖^2 ∂weightedVolume b) ≤
      ∑ v : Fin n → I, ∑ w : Fin n → I,
        powerWeight p v * powerWeight p w * kernel b (powerPosition Z v) (powerPosition Z w) := by
  change (∫ ξ, ‖(∑ i, (p i:ℂ)*f i*(char ξ) (Multiplicative.ofAdd (Z i)))^n‖^2
    ∂weightedVolume b) ≤ _
  apply character_power_energy (I := I) (Y := V) (G := V)
    (weightedVolume b) char p hp f hf Z n (kernel b) (kernel_nonneg hb)
  · intro u v
    exact integrable_pair hb u v
  · intro u v
    exact (norm_integral_wave_pair hb u v).le


theorem weightedVolume_finite {b : ℝ} (hb : 0<b) :
    IsFiniteMeasure (weightedVolume b : Measure V) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℂ)≠0)).mp
    (by simpa [wave] using integrable_pair (V:=V) hb (0:V) 0)

/-- The Lebesgue integral on the actual frequency ball is bounded
by the weighted pair energy, with no signed approximation of the
positive majorant. -/
theorem gaussian_ball_power_energy {b R : ℝ} (hb : 0<b)
    (p : I → ℝ) (hp : ∀ i, 0≤p i) (f : I → ℂ) (hf : ∀ i, ‖f i‖≤1)
    (Z : I → V) (n : ℕ) :
    (∫ ξ in Metric.closedBall (0:V) R, ‖(∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n‖^2) ≤
      Real.exp (b*R^2) * ∑ v : Fin n → I, ∑ w : Fin n → I,
        powerWeight p v * powerWeight p w * kernel b (powerPosition Z v) (powerPosition Z w) := by
  let U (ξ : V) : ℝ := ‖(∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n‖^2
  let S := Metric.closedBall (0:V) R
  letI : IsFiniteMeasure (weightedVolume b : Measure V) := weightedVolume_finite hb
  have hm : Measurable U := by unfold U wave; fun_prop
  have hdom (ξ : V) :
      ‖∑ i, (p i:ℂ)*f i*wave ξ (Z i)‖ ≤ ∑ i, p i*‖f i‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (hp i)]
  have hnonneg (ξ : V) : 0 ≤ U ξ := sq_nonneg _
  have hI : Integrable U (weightedVolume b) := by
    refine (integrable_const (((∑ i, p i*‖f i‖)^n)^2 : ℝ)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (hnonneg ξ)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hdom ξ) n) 2
  have wEq (ξ : V) : (weightNN b ξ : ℝ) = weight b ξ := by
    rw [weightNN,weight,Real.coe_toNNReal _ (Real.exp_nonneg _)]
  have hWeighted : Integrable (fun ξ => weight b ξ*U ξ) := by
    have h := (integrable_withDensity_iff_integrable_smul (measurable_weightNN b)).mp hI
    exact h.congr (Filter.Eventually.of_forall fun ξ => by
      change ((weightNN b ξ : ℝ)*U ξ) = _
      rw [wEq])
  have hEq : (∫ ξ, weight b ξ*U ξ) = ∫ ξ, U ξ ∂weightedVolume b := by
    rw [weightedVolume,integral_withDensity_eq_integral_smul (measurable_weightNN b)]
    apply integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change _ = (weightNN b ξ : ℝ)*U ξ
    rw [wEq]
  have hM : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hInd_nonneg (ξ : V) : 0 ≤ S.indicator U ξ :=
    Set.indicator_nonneg (fun x _ => hnonneg x) ξ
  have hDom (ξ : V) : S.indicator U ξ ≤ Real.exp (b*R^2)*(weight b ξ*U ξ) := by
    by_cases hξ : ξ∈S
    · rw [Set.indicator_of_mem hξ,← mul_assoc]
      have hNorm : ‖ξ‖ ≤ R := by simpa only [S,Metric.mem_closedBall,dist_zero_right] using hξ
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_dilated_weight hb.le hNorm)
        (hnonneg ξ)
    · rw [Set.indicator_of_notMem hξ]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hnonneg ξ))
  calc
    _ = ∫ ξ, S.indicator U ξ := (integral_indicator hM).symm
    _ ≤ ∫ ξ, Real.exp (b*R^2)*(weight b ξ*U ξ) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall hInd_nonneg)
        (hWeighted.const_mul _) (Filter.Eventually.of_forall hDom)
    _ = Real.exp (b*R^2)*(∫ ξ, U ξ ∂weightedVolume b) := by rw [integral_const_mul,hEq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_power_energy hb p hp f hf Z n) (Real.exp_nonneg _)

end ConditionalPowers.GaussianPower
