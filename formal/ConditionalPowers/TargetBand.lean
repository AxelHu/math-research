import ConditionalPowers.ActualSampling
import ConditionalPowers.SchwartzEnvelope
import ConditionalPowers.RapidTail

/-! The Lebesgue-ball/exterior decomposition of the same finite
Fourier amplitude under a genuine supported target measure. -/
noncomputable section
namespace ConditionalPowers.TargetBand

open MeasureTheory Metric Set ActualSampling FourierSampling SchwartzEnvelope SamplingTransfer
open scoped ENNReal NNReal FourierTransform
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def kernelBudget (V : Type*) [AddCommGroup V] [Module ℝ V] (C : ℝ) (N : ℕ) (A : ℝ≥0∞) :=
  ENNReal.ofReal (C*(2:ℝ)^N) * (ENNReal.ofReal (3^Module.finrank ℝ V)*A) *
    (1-ENNReal.ofReal (((2:ℝ)^N)⁻¹)*ENNReal.ofReal (2^Module.finrank ℝ V))⁻¹

/-- The actual Frostman-style target integral splits into a scaled
Lebesgue ball energy and a rapidly decaying exterior envelope. -/
theorem target_integral_of_envelope (g : SchwartzMap V ℂ) (ω : Measure V) [IsFiniteMeasure ω]
    (c : I → ℂ) (Z : I → V) (hG : ∀ i, 𝓕 (g : V → ℂ) (-Z i)=1)
    (A : ℝ≥0∞) (hCap : ∀ y, ω (closedBall y 1) ≤ A)
    (R : ℝ) (hω : ∀ᵐ x ∂ω, ‖x‖≤R) (N : ℕ)
    {C : ℝ} (hC : 0≤C) (hDecay : ∀ z : V, ‖g z‖ ≤ C/(1+‖z‖)^N) :
      (∫⁻ x, ENNReal.ofReal (‖amplitude c Z x‖^2) ∂ω) ≤
      ENNReal.ofReal (∫ x : V, ‖g x‖) *
        ((kernelBudget V C N A)*
          (∫⁻ y in closedBall (0:V) (2*R), ENNReal.ofReal (‖amplitude c Z y‖^2)) +
          ∫⁻ y in (closedBall (0:V) (2*R))ᶜ,
            ENNReal.ofReal (2^N*C/(1+‖y‖)^N)*ω univ * ENNReal.ofReal (‖amplitude c Z y‖^2)) := by
  have hU := targetKernel_of_envelope g ω A hCap N hC hDecay
  refine (target_energy_transfer g ω c Z hG).trans ?_
  apply mul_le_mul_right
  let S := closedBall (0:V) (2*R)
  let F (y : V) := ENNReal.ofReal (‖amplitude c Z y‖^2)
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (((continuous_amplitude c Z).norm.pow 2).measurable)
  refine (split_energy volume S isClosed_closedBall.measurableSet (targetKernel g ω) F
    (kernelBudget V C N A) hF (fun y _ => hU y)).trans ?_
  apply add_le_add_right
  apply setLIntegral_mono' isClosed_closedBall.measurableSet.compl
  intro y hy
  apply mul_le_mul_left
  exact targetKernel_exterior g ω hC N hDecay hω y
    (le_of_lt (lt_of_not_ge (fun h => hy (mem_closedBall.mpr (by simpa [dist_zero_right] using h)))))


/-- The actual Frostman-style target integral splits into a scaled
Lebesgue ball energy and a rapidly decaying exterior envelope. -/
theorem controlled_target_integral (g : SchwartzMap V ℂ) (ω : Measure V) [IsFiniteMeasure ω]
    (c : I → ℂ) (Z : I → V) (hG : ∀ i, 𝓕 (g : V → ℂ) (-Z i)=1)
    (A : ℝ≥0∞) (hCap : ∀ y, ω (closedBall y 1) ≤ A)
    (R : ℝ) (hω : ∀ᵐ x ∂ω, ‖x‖≤R) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧
      (∫⁻ x, ENNReal.ofReal (‖amplitude c Z x‖^2) ∂ω) ≤
      ENNReal.ofReal (∫ x : V, ‖g x‖) *
        ((kernelBudget V C N A)*
          (∫⁻ y in closedBall (0:V) (2*R), ENNReal.ofReal (‖amplitude c Z y‖^2)) +
          ∫⁻ y in (closedBall (0:V) (2*R))ᶜ,
            ENNReal.ofReal (2^N*C/(1+‖y‖)^N)*ω univ * ENNReal.ofReal (‖amplitude c Z y‖^2)) := by
  obtain ⟨C,hC,hDecay⟩ := schwartz_envelope g N
  exact ⟨C,hC,target_integral_of_envelope g ω c Z hG A hCap R hω N hC hDecay⟩

/-- Up to the stated constant, the frequency integral for the
supported target is the unit mass cap times the actual local
Lebesgue energy, with an exterior error of arbitrary order k. -/
theorem target_rapid_tail_of_envelope (g : SchwartzMap V ℂ) (ω : Measure V) [IsFiniteMeasure ω]
    (c : I → ℂ) (Z : I → V) (hG : ∀ i, 𝓕 (g : V → ℂ) (-Z i)=1)
    (A : ℝ≥0∞) (hCap : ∀ y, ω (closedBall y 1) ≤ A)
    (R : ℝ) (hR : 0≤R) (hω : ∀ᵐ x ∂ω, ‖x‖≤R) (k : ℕ)
    {C : ℝ} (hC : 0≤C) (hDecay : ∀ z : V, ‖g z‖ ≤ C/(1+‖z‖)^(Module.finrank ℝ V+1+k)) :
      (∫⁻ x, ENNReal.ofReal (‖amplitude c Z x‖^2) ∂ω) ≤
      ENNReal.ofReal (∫ x : V, ‖g x‖) *
        ((kernelBudget V C (Module.finrank ℝ V+1+k) A)*
          (∫⁻ y in closedBall (0:V) (2*R), ENNReal.ofReal (‖amplitude c Z y‖^2)) +
          (ENNReal.ofReal (2^(Module.finrank ℝ V+1+k)*C) * ω univ *
            ENNReal.ofReal ((∑ i, ‖c i‖)^2)) *
            (ENNReal.ofReal (((1+2*R)^k)⁻¹) * RapidTail.tailBase V)) := by
  let N := Module.finrank ℝ V+1+k
  have h := target_integral_of_envelope g ω c Z hG A hCap R hω N hC hDecay
  refine h.trans ?_
  apply mul_le_mul_right
  apply add_le_add_right
  let S := (closedBall (0:V) (2*R))ᶜ
  let b := ENNReal.ofReal (2^N*C) * ω univ * ENNReal.ofReal ((∑ i, ‖c i‖)^2)
  let U (y : V) := ENNReal.ofReal (((1+‖y‖)^N)⁻¹)
  have hU : Measurable U := by unfold U; fun_prop
  change (∫⁻ y in S, ENNReal.ofReal (2^N*C/(1+‖y‖)^N)*ω univ *
    ENNReal.ofReal (‖amplitude c Z y‖^2)) ≤
      b*(ENNReal.ofReal (((1+2*R)^k)⁻¹)*RapidTail.tailBase V)
  calc
    _ ≤ ∫⁻ y in S, b*U y := by
      apply lintegral_mono
      intro y
      dsimp only [b,U]
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2^N*C)]
      have hF := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (amplitude_norm_le c Z y) 2)
      calc
        _ = (ENNReal.ofReal (2^N*C)*ω univ * ENNReal.ofReal (((1+‖y‖)^N)⁻¹)) *
            ENNReal.ofReal (‖amplitude c Z y‖^2) := by ac_rfl
        _ ≤ _ * ENNReal.ofReal ((∑ i, ‖c i‖)^2) := mul_le_mul_right hF _
        _ = _ := by ac_rfl
    _ = b*(∫⁻ y in S,U y) := lintegral_const_mul _ hU
    _ ≤ _ := mul_le_mul_right (RapidTail.polynomial_tail (V:=V) (by linarith) k) _

/-- Up to the stated constant, the frequency integral for the
supported target is the unit mass cap times the actual local
Lebesgue energy, with an exterior error of arbitrary order k. -/
theorem target_integral_with_rapid_tail (g : SchwartzMap V ℂ) (ω : Measure V) [IsFiniteMeasure ω]
    (c : I → ℂ) (Z : I → V) (hG : ∀ i, 𝓕 (g : V → ℂ) (-Z i)=1)
    (A : ℝ≥0∞) (hCap : ∀ y, ω (closedBall y 1) ≤ A)
    (R : ℝ) (hR : 0≤R) (hω : ∀ᵐ x ∂ω, ‖x‖≤R) (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧
      (∫⁻ x, ENNReal.ofReal (‖amplitude c Z x‖^2) ∂ω) ≤
      ENNReal.ofReal (∫ x : V, ‖g x‖) *
        ((kernelBudget V C (Module.finrank ℝ V+1+k) A)*
          (∫⁻ y in closedBall (0:V) (2*R), ENNReal.ofReal (‖amplitude c Z y‖^2)) +
          (ENNReal.ofReal (2^(Module.finrank ℝ V+1+k)*C) * ω univ *
            ENNReal.ofReal ((∑ i, ‖c i‖)^2)) *
            (ENNReal.ofReal (((1+2*R)^k)⁻¹) * RapidTail.tailBase V)) := by
  obtain ⟨C,hC,hDecay⟩ := schwartz_envelope g (Module.finrank ℝ V+1+k)
  exact ⟨C,hC,target_rapid_tail_of_envelope g ω c Z hG A hCap R hR hω k hC hDecay⟩

end ConditionalPowers.TargetBand
