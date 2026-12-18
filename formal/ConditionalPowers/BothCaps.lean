import ConditionalPowers.TargetBand
import ConditionalPowers.GaussianCap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Joint use of the convolution small-ball cap and the frequency
target small-ball cap, on the very same powered Fourier amplitude. -/
noncomputable section
namespace ConditionalPowers.BothCaps

open MeasureTheory Metric Set GaussianPairs PowerExpansion ActualSampling TargetBand
open GaussianMajorant GaussianCap DyadicEnergy SchwartzEnvelope
open scoped ENNReal NNReal FourierTransform
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def sourceBudget (V : Type*) [AddCommGroup V] [Module ℝ V]
    (b R : ℝ) (r : ℝ≥0) (A : ℝ≥0∞) :=
  ENNReal.ofReal (Real.exp (b*R^2)) *
    (ENNReal.ofReal (strength b (Module.finrank ℝ V)) *
      (ENNReal.ofReal (3^Module.finrank ℝ V)*A) *
     (1 - ENNReal.ofReal (Real.exp (-Real.pi^2*(r:ℝ)^2/b)) *
       ENNReal.ofReal (2^Module.finrank ℝ V))⁻¹)

set_option maxHeartbeats 3000000 in
/-- This comparison includes both actual measures from the transverse
Fourier lemma. It keeps their caps and the Gaussian scale explicit,
so that the exterior error can be optimized without changing either
of the two measures. -/
theorem target_power_fixed_envelope (g : SchwartzMap V ℂ)
    (ω : Measure V) [IsFiniteMeasure ω] (hω1 : ω univ ≤ 1)
    {b : ℝ} (hb : 0<b) {r : ℝ≥0} (hr : 0<r)
    (p : I → ℝ) (hp : ∀ i, 0≤p i) (hp1 : ∑ i,p i ≤ 1)
    (f : I → ℂ) (hf : ∀ i, ‖f i‖≤1) (Z : I → V) (n : ℕ)
    (hg : ∀ v : Fin n → I, 𝓕 (g : V → ℂ) (-powerPosition Z v)=1)
    (A B : ℝ≥0∞)
    (hA : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
      (powerPosition Z) (closedBall z r) ≤ A)
    (hB : ∀ y, ω (closedBall y 1) ≤ B)
    (R : ℝ) (hR : 0≤R) (hω : ∀ᵐ x ∂ω, ‖x‖≤R) (k : ℕ)
    {C : ℝ} (hC : 0≤C) (hDecay : ∀ z : V, ‖g z‖ ≤ C/(1+‖z‖)^(Module.finrank ℝ V+1+k)) :
      (∫⁻ ξ, ENNReal.ofReal (‖(∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n‖^2) ∂ω) ≤
        ENNReal.ofReal (∫ x : V, ‖g x‖) *
          (kernelBudget V C (Module.finrank ℝ V+1+k) B * sourceBudget V b (2*R) r A +
           ENNReal.ofReal (2^(Module.finrank ℝ V+1+k)*C) *
            (ENNReal.ofReal (((1+2*R)^k)⁻¹) * RapidTail.tailBase V)) := by
  let c (v : Fin n → I) := powerAmplitude p f v
  let ZZ (v : Fin n → I) := powerPosition Z v
  have hEq (ξ : V) :
      (∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n = amplitude c ZZ ξ :=
    character_power (char ξ) p f Z n
  have hTotal : ∑ v, ‖c v‖ ≤ 1 := by
    refine (Finset.sum_le_sum fun v _ => norm_powerAmplitude_le p f hp hf v).trans ?_
    rw [sum_powerWeight]
    exact pow_le_one₀ (Finset.sum_nonneg fun i _ => hp i) hp1
  have H := target_rapid_tail_of_envelope g ω c ZZ hg B hB R hR hω k hC hDecay
  let N := Module.finrank ℝ V+1+k
  let Q := closedBall (0:V) (2*R)
  let U (ξ : V) := ‖amplitude c ZZ ξ‖^2
  have hInt : IntegrableOn U Q :=
    ((continuous_amplitude c ZZ).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hBall : (∫⁻ y in Q, ENNReal.ofReal (U y)) ≤ sourceBudget V b (2*R) r A := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun y => sq_nonneg _)]
    simpa only [U, Q, ← hEq, sourceBudget] using
      ball_energy_small_ball_cap hb hr p hp hp1 f hf Z n A hA
  have hWeight : ω univ * ENNReal.ofReal ((∑ i, ‖c i‖)^2) ≤ 1 := by
    have hS : ENNReal.ofReal ((∑ i, ‖c i‖)^2) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        (pow_le_one₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) hTotal)
    exact (mul_le_mul' hω1 hS).trans_eq (one_mul _)
  simp_rw [hEq]
  refine H.trans ?_
  apply mul_le_mul_right
  apply add_le_add
  · exact mul_le_mul_right hBall _
  · let P := ENNReal.ofReal (2^N*C)
    let T := ENNReal.ofReal (((1+2*R)^k)⁻¹) * RapidTail.tailBase V
    change P * ω univ * ENNReal.ofReal ((∑ i, ‖c i‖)^2) * T ≤ P*T
    calc
      _ = (ω univ * ENNReal.ofReal ((∑ i, ‖c i‖)^2)) * (P*T) := by ac_rfl
      _ ≤ 1 * (P*T) := mul_le_mul_left hWeight _
      _ = _ := one_mul _

set_option maxHeartbeats 3000000 in
/-- This comparison includes both actual measures from the transverse
Fourier lemma. It keeps their caps and the Gaussian scale explicit,
so that the exterior error can be optimized without changing either
of the two measures. -/
theorem target_power_from_both_caps (g : SchwartzMap V ℂ)
    (ω : Measure V) [IsFiniteMeasure ω] (hω1 : ω univ ≤ 1)
    {b : ℝ} (hb : 0<b) {r : ℝ≥0} (hr : 0<r)
    (p : I → ℝ) (hp : ∀ i, 0≤p i) (hp1 : ∑ i,p i ≤ 1)
    (f : I → ℂ) (hf : ∀ i, ‖f i‖≤1) (Z : I → V) (n : ℕ)
    (hg : ∀ v : Fin n → I, 𝓕 (g : V → ℂ) (-powerPosition Z v)=1)
    (A B : ℝ≥0∞)
    (hA : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
      (powerPosition Z) (closedBall z r) ≤ A)
    (hB : ∀ y, ω (closedBall y 1) ≤ B)
    (R : ℝ) (hR : 0≤R) (hω : ∀ᵐ x ∂ω, ‖x‖≤R) (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧
      (∫⁻ ξ, ENNReal.ofReal (‖(∑ i, (p i:ℂ)*f i*wave ξ (Z i))^n‖^2) ∂ω) ≤
        ENNReal.ofReal (∫ x : V, ‖g x‖) *
          (kernelBudget V C (Module.finrank ℝ V+1+k) B * sourceBudget V b (2*R) r A +
           ENNReal.ofReal (2^(Module.finrank ℝ V+1+k)*C) *
            (ENNReal.ofReal (((1+2*R)^k)⁻¹) * RapidTail.tailBase V)) := by
  obtain ⟨C,hC,hDecay⟩ := schwartz_envelope g (Module.finrank ℝ V+1+k)
  exact ⟨C,hC,target_power_fixed_envelope g ω hω1 hb hr p hp hp1 f hf Z n hg
    A B hA hB R hR hω k hC hDecay⟩

end ConditionalPowers.BothCaps
