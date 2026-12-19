import MultiplicativeConvolutions.DyadicSchwartzCutoff
import MultiplicativeConvolutions.ScaledBandTaylor
/-! Uniform constants and explicit annulus for all genuine scaled dyadic difference kernels. -/
noncomputable section
namespace MultiplicativeConvolutions.TrueBandKernel
open Set Filter MeasureTheory Metric
open MultiplicativeConvolutions.DyadicSchwartzCutoff MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.ScaledBandTaylor
open scoped FourierTransform SchwartzMap ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
def fourierBound (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  SchwartzMap.seminorm ℝ 0 0 (𝓕 (baseBand V))
theorem fourier_bound {N : ℝ} (hN : 0<N) (ξ : V) : ‖𝓕 (scaledBand N (baseBand V)) ξ‖≤fourierBound V := by
  rw [scaledBand_fourier hN,←SchwartzMap.fourier_coe]
  exact SchwartzMap.norm_le_seminorm ℝ _ _
theorem fourier_integrable {N : ℝ} (hN : 0<N) : Integrable (𝓕 (scaledBand N (baseBand V))) := by
  rw [←schwartzScale_eq hN.ne',←SchwartzMap.fourier_coe]
  exact SchwartzMap.integrable _
theorem scaled_annulus {N : ℝ} (hN : 0<N) (ξ : V) (hx : 𝓕 (scaledBand N (baseBand V)) ξ≠0) :
    N≤‖ξ‖ ∧ ‖ξ‖≤4*N := by
  rw [scaledBand_fourier hN] at hx
  obtain ⟨h₁,h₂⟩:=baseBand_annular _ hx
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le),←div_eq_inv_mul] at h₁ h₂
  exact ⟨by simpa only [one_mul] using (le_div_iff₀ hN).mp h₁,(div_le_iff₀ hN).mp h₂⟩
theorem true_tail {N τ : ℝ} (hN : 0<N) (hτ : 0<τ) (k : ℕ) :
    (∫⁻ x in (ball (0:V) τ)ᶜ,ENNReal.ofReal ‖scaledBand N (baseBand V) x‖)≤
      ENNReal.ofReal (((N*τ)^k)⁻¹*(∫ y,‖y‖^k*‖baseBand V y‖)) := by
  simp only [ofReal_norm]
  rw [←ofReal_integral_norm_eq_lintegral_enorm (scaledBand_integrable hN (baseBand V)).integrableOn]
  exact ENNReal.ofReal_le_ofReal (scaledBand_l1_tail hN hτ _ k)
end MultiplicativeConvolutions.TrueBandKernel
