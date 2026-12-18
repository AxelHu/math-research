import ConditionalPowers

open Filter Topology MeasureTheory Set Real
open scoped NNReal ENNReal

noncomputable section
namespace ConditionalPowers.IndependentBandRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The analytic density conclusion in the Section 5 cylinder argument.
The L^1 band decay, the uniform size of each band, the smooth translation
bounds, and weak convergence are explicit hypotheses. The approximating
functions and their differences need not be positive. -/
theorem regular_density {ν μ : Measure E} [ν.IsAddRightInvariant] [SigmaFinite ν]
    [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (f : ℕ → E → ℝ) (hf : ∀ j, Integrable (f j) ν)
    {c k D : ℝ} (hc : 0<c) (hk : 0≤k) (hD : 0≤D) (A B B₀ : ℝ≥0)
    (h₁ : ∀ j, (∫⁻ x, ‖f (j+1) x-f j x‖ₑ ∂ν)≤(A:ℝ≥0∞)*((2:ℝ≥0∞)^j)^(-c))
    (hSup : ∀ j, ∀ᵐ x ∂ν, ‖f (j+1) x-f j x‖ₑ≤(B:ℝ≥0∞)*((2:ℝ≥0∞)^j)^k)
    (hbase : ∀ᵐ x ∂ν, ‖f 0 x‖ₑ≤(B₀:ℝ≥0∞))
    (grad : ∀ j h, (∫ x, ‖f j (x+h)-f j x‖ ∂ν)≤D*(2:ℝ)^j*‖h‖)
    (weak : ∀ u : E → ℝ, Continuous u → ∀ R : ℝ, 0≤R → (∀ x, ‖u x‖≤R) →
      Tendsto (fun j => ∫ x, u x*f j x ∂ν) atTop (𝓝 (∫ x, u x ∂μ))) :
    ∃ g : E → ℝ, μ=ν.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      Integrable g ν ∧ (∃ ε : ℝ, 0<ε ∧ MemLp g (ENNReal.ofReal (1+ε)) ν) ∧
      (∃ C : ℝ, 0<C ∧ ∀ h, (∫ x, ‖g (x+h)-g x‖ ∂ν)≤C*‖h‖^(min (c/2) (1/2))) :=
  BandLimit.regular_density_of_bands f hf hc hk hD A B B₀ h₁ hSup hbase grad weak

#print axioms regular_density

end ConditionalPowers.IndependentBandRegularity
