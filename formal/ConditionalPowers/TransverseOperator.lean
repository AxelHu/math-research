import ConditionalPowers.TransverseMoment
import ConditionalPowers.OperatorDecay

/-! The manuscript's transverse Fourier operator lemma
with a finite prefix law, unscaled target, and general amplitudes. -/
noncomputable section
universe uPrefix
namespace ConditionalPowers.TransverseOperator

open MeasureTheory Metric Set GaussianPairs PowerExpansion FourierSampling DyadicEnergy
open TransverseMoment OperatorDecay
open scoped ENNReal

variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The source and target caps are on physical balls of radius M⁻¹.
The source is the actual p-fold convolution of the finite prefix law.
The finite positive constant is uniform over targets, prefixes,
positions, scales and all amplitudes. In particular the exponent is
the manuscript's beta = (alpha - eta)/(2*n). -/
theorem transverse_fourier_operator_over_prefixes (n : ℕ) (hn : 1≤n)
    (R Q : ℝ) (hR : 0≤R) (hQ : 0<Q)
    (A B : ℝ≥0∞) (hAf : A<∞) (hBf : B<∞) (α η : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ (I : Type uPrefix) [Fintype I] (M : ℝ) (_ : 1≤M)
      (p : I → ℝ) (_ : ∀ i,0≤p i) (_ : ∑ i,p i≤1)
      (Z : I → V) (_ : ∀ i,‖Z i‖≤R)
      (ω : Measure V) [IsFiniteMeasure ω] (_ : ω univ≤1)
      (_ : ∀ᵐ a ∂ω, ‖a‖≤Q)
      (_ : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z) (closedBall z M⁻¹) ≤ A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
      (_ : ∀ y, ω (closedBall y M⁻¹) ≤ B*ENNReal.ofReal (M^(-α)))
      (f : I → ℂ),
      (∫ a, ‖∑ i, (p i:ℂ)*f i*wave (M • a) (Z i)‖^2 ∂ω) ≤
        C*M^(-((α-η)/(2*(n:ℝ))))*(∑ i, p i*‖f i‖^2) := by
  obtain ⟨D,hD,H⟩ := transverse_high_moment_over_prefixes (V:=V) n R Q hR hQ A B hAf hBf α η
  refine ⟨4*D^(1/(2*(n:ℝ))),by positivity,?_⟩
  intro I _ M hM p hp hp1 Z hZ ω _ hω hQω hA hB f
  let K (a : V) (i : I) := wave (M • a) (Z i)
  have hm (i : I) : Measurable (fun a => K a i) :=
    ((continuous_wave (Z i)).comp (continuous_const.smul continuous_id)).measurable
  have hK (a : V) (i : I) : ‖K a i‖ ≤ 1 := (wave_norm _ _).le
  have hMom (f : I → ℂ) (hf : ∀ i,‖f i‖≤1) :
      (∫ a, ‖(applyKernel p K f a)^n‖^2 ∂ω) ≤ D*M^(-(α-η)) := by
    rw [neg_sub]
    simpa only [applyKernel,K,mul_right_comm] using H I M hM p hp hp1 Z hZ ω hω hQω hA hB f hf
  have hBound := operator_from_decay ω hω p K hp hm hK hn (by linarith) hD (α-η) hMom f
  simpa only [applyKernel,K,sigma,mul_right_comm,neg_div] using hBound

/-- Specialization to one fixed finite prefix alphabet. -/
theorem transverse_fourier_operator (n : ℕ) (hn : 1≤n)
    (R Q : ℝ) (hR : 0≤R) (hQ : 0<Q)
    (A B : ℝ≥0∞) (hAf : A<∞) (hBf : B<∞) (α η : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ (M : ℝ) (_ : 1≤M)
      (p : I → ℝ) (_ : ∀ i,0≤p i) (_ : ∑ i,p i≤1)
      (Z : I → V) (_ : ∀ i,‖Z i‖≤R)
      (ω : Measure V) [IsFiniteMeasure ω] (_ : ω univ≤1)
      (_ : ∀ᵐ a ∂ω, ‖a‖≤Q)
      (_ : ∀ z, atomic (fun v : Fin n → I => ENNReal.ofReal (powerWeight p v))
        (powerPosition Z) (closedBall z M⁻¹) ≤ A*ENNReal.ofReal (M^(-(Module.finrank ℝ V:ℝ)+η)))
      (_ : ∀ y, ω (closedBall y M⁻¹) ≤ B*ENNReal.ofReal (M^(-α)))
      (f : I → ℂ),
      (∫ a, ‖∑ i, (p i:ℂ)*f i*wave (M • a) (Z i)‖^2 ∂ω) ≤
        C*M^(-((α-η)/(2*(n:ℝ))))*(∑ i, p i*‖f i‖^2) := by
  obtain ⟨C,hC,H⟩ := transverse_fourier_operator_over_prefixes (V:=V) n hn R Q hR hQ A B hAf hBf α η
  exact ⟨C,hC,H I⟩

end ConditionalPowers.TransverseOperator
