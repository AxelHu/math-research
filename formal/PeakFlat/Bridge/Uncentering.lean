import PeakFlat.Bridge.CenteredEndpoints
import PeakFlat.Bridge.GridDimensions
import PeakFlat.Bridge.SetDimensions
import PeakFlat.IdentityArrayLaw

/-! Simultaneous translation invariance for the two paper theorems,
including convolution order, support bounds and all spectral exponents. -/

noncomputable section
namespace PeakBridge
open MeasureTheory Filter Topology Module Grid
open PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz PeakFlat.ActualMeshRate
  PeakFlat.FourierGaugeTranslation PeakFlat.ConvolutionEntropy PeakFlat.IdentityArrayLaw
  PeakFlat.MeshRenyiDimensions PeakFlat.MeshInfinityDimensions PeakFlat.MeshShannonDimensions
  PeakFlat.DyadicPackingMeasure PeakFlat.HausdorffRate PeakFlat.ActualMoment
  PeakFlat.NormalizedLowerSpectrum PeakFlat.CoverExponent PeakFlat.ActualSpectrumUpperRate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem phase_nsmul_right (x c : V) (m : ℕ) : phase x (m • c)=(phase x c)^m := by
  have h (y : V) : phase x y = phase y x := by unfold phase; rw [real_inner_comm]
  rw [h,h c]
  induction m with
  | zero => rw [zero_smul,phase_zero,pow_zero]
  | succ m ih => rw [succ_nsmul,phase_add,ih,pow_succ]

theorem convolution_translate (ν : Measure V) [IsProbabilityMeasure ν] (c : V) (m : ℕ) :
    convolutionPower (translate ν c) m=translate (convolutionPower ν m) (m • c) := by
  letI := translate_probability ν c
  letI := convolutionPower_probability ν m
  letI := convolutionPower_probability (translate ν c) m
  letI := translate_probability (convolutionPower ν m) (m • c)
  apply eq_of_normalized_fourier
  intro x
  rw [fourier_translate,fourier_convolutionPower,fourier_convolutionPower,fourier_translate,
    phase_nsmul_right,mul_pow]

theorem spectrum_translate (ν : Measure V) [IsProbabilityMeasure ν] (c : V) :
    SpectrumLimits (translate ν c) ↔ SpectrumLimits ν := by
  have h (δ t : ℝ) : actualSpectrum (translate ν c) δ t=actualSpectrum ν δ t := by
    unfold actualSpectrum
    simp only [fourier_translate,norm_mul,phase_norm,one_mul]
  have hf (δ) : spectrumLog (translate ν c) δ=spectrumLog ν δ := by
    ext t
    simp only [spectrumLog,h]
  have hg (δ) : coverLog (translate ν c) δ=coverLog ν δ := by
    ext t
    simp only [coverLog,h]
  simp only [SpectrumLimits,peak_height_translate,lowerExponent,upperSpectrumExponent,
    lowerCoverExponent,upperCoverExponent,hf,hg,h]

theorem roots_translate (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {R S : ℝ}
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S)
    (f g : Measure V → ℝ → ℝ)
    (h : ∀ (μ : Measure V) [IsProbabilityMeasure μ] (b : V) (r s : ℝ),
      (∀ᵐ x ∂μ, ‖x‖ ≤ r) → (∀ᵐ x ∂translate μ b, ‖x‖ ≤ s) →
      f μ r = f (translate μ b) s ∧ g μ r = g (translate μ b) s) (t : ℝ) :
    let D := fun (u : Measure V → ℝ → ℝ) (μ : Measure V) (Q : ℝ) (n : ℕ) =>
      (finrank ℝ V:ℝ) - u (convolutionPower μ (n+1)) (((n+1:ℕ):ℝ)*Q)
    Roots (D f (translate ν c) S) (D g (translate ν c) S) t →
      Roots (D f ν R) (D g ν R) t := by
  letI := translate_probability ν c
  intro D
  have he (n : ℕ) :
      D f ν R n=D f (translate ν c) S n ∧ D g ν R n=D g (translate ν c) S n := by
    letI := convolutionPower_probability ν (n+1)
    have hδ := ae_convolutionPower_norm (translate ν c) S hS (n+1)
    rw [convolution_translate] at hδ
    obtain ⟨hf,hg⟩ := h (convolutionPower ν (n+1)) _ _ _
      (ae_convolutionPower_norm ν R hR (n+1)) hδ
    dsimp only [D]
    rw [convolution_translate,hf,hg]
    exact ⟨rfl,rfl⟩
  rw [show D f ν R=D f (translate ν c) S by funext n; exact (he n).1,
      show D g ν R=D g (translate ν c) S by funext n; exact (he n).2]
  exact id

theorem uncenter (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {R S : ℝ}
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S)
    (H : PaperLimits (translate ν c) S) : PaperLimits ν R := by
  have hp := peak_height_translate ν c
  have tr := roots_translate ν c hR hS
  refine ⟨hp ▸ H.range,?_,?_,?_,?_,?_,(spectrum_translate ν c).mp H.spectrum⟩
  · intro q hq hq₁
    exact tr (fun μ Q => renyiLowerDim μ Q q) (fun μ Q => renyiUpperDim μ Q q)
      (fun μ _ b _ _ h h' => renyi_translate μ b h h' hq) _ (hp ▸ H.finite q hq hq₁)
  · exact tr shannonLowerDim shannonUpperDim (fun μ _ b _ _ h h' => shannon_translate μ b h h')
      _ (hp ▸ H.shannon)
  · exact tr (fun μ _ => lowerInfinityDim μ) (fun μ _ => upperInfinityDim μ)
      (fun μ _ b _ _ h h' => infinity_translate μ b h h') _ (hp ▸ H.maximum)
  · exact tr (fun μ _ => hausdorffLowerDim μ) (fun μ _ => hausdorffUpperDim μ)
      (fun μ _ b _ _ _ _ => hausdorff_translate μ b) _ (hp ▸ H.hausdorff)
  · exact tr (fun μ _ => packingLowerDim μ) (fun μ _ => packingUpperDim μ)
      (fun μ _ b _ _ _ _ => packing_translate μ b) _ (hp ▸ H.packing)

end PeakBridge
