import PeakFlat.FourierStrict
import PeakFlat.ConvolutionMaxUpper
import PeakFlat.ActualSpectrumUpperRate
import PeakFlat.DifferenceMomentUpper
import Mathlib.Tactic

/-! The centered compact, affinely spanning self-similar inputs of the
paper satisfy the auxiliary Fourier and moment hypotheses. -/
noncomputable section
namespace PeakFlat.FractalConcentrationInputs
open MeasureTheory Measure Set Metric Module Filter Topology
open ActualFourierLaw ActualMeshRate FourierCollision FourierStrict StoppedShiftLaw
open ScaledSimilarityClosure ConvolutionMaxUpper ActualSpectrumUpperRate DifferenceMomentUpper
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Nontrivial V]
  [MeasurableSpace V] [BorelSpace V]

omit [Nontrivial V] [CompleteSpace V] in
theorem differenceLaw_ae_norm_le (ν : Measure V) [IsProbabilityMeasure ν]
    {Q : ℝ} (hSupp : ∀ᵐ x ∂ν,‖x‖≤Q) : ∀ᵐ y ∂differenceLaw ν,‖y‖≤2*Q := by
  have hSub : Measurable (fun z : V×V=>z.1-z.2) := by fun_prop
  rw [differenceLaw,ae_map_iff hSub.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
  apply (ae_prod_iff_ae_ae
    (show MeasurableSet {z : V×V | ‖z.1-z.2‖≤2*Q} from
      (isClosed_le (by fun_prop) continuous_const).measurableSet)).mpr
  filter_upwards [hSupp] with x hx
  filter_upwards [hSupp] with y hy
  exact (norm_sub_le x y).trans (by linarith)

omit [Nontrivial V] [CompleteSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem support_spans_from_affine (ν : Measure V) (hSpan : affineSpan ℝ ν.support=⊤) :
    Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤ ∧
      Submodule.span ℝ ν.support=⊤ := by
  have he : (fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support)=ν.support-ᵥν.support := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
  have hh : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤ := by
    rw [he,←vectorSpan_def ℝ]
    exact AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V V hSpan
  refine ⟨hh,top_unique ?_⟩
  rw [←hh,Submodule.span_le]
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

omit [Nontrivial V] in
theorem strict_from_scaled_similarity_system {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν] (p : Fin J→ℝ≥0∞)
    (A : Fin J→V→L[ℝ] V) (w : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    {a β R : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    (hR : 0≤R) (hSupp : ∀ x∈ν.support,‖x‖≤R)
    (hSpan : affineSpan ℝ ν.support=⊤) : ∀ v : V,v≠0 → ‖fourier ν v‖<1 := by
  let μ (j : Fin J) := ν.map (fun x=>A j x+w j)
  letI (j : Fin J) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_map (by fun_prop)
  have hSum : ∑ j,p j=1 := sum_weights_of_actual_mixture ν μ p hν.symm
  have hReal : ∑ j,(p j).toReal=1 := by
    have H := congrArg ENNReal.toReal hSum
    rwa [ENNReal.toReal_sum (fun j _=>hp j),ENNReal.toReal_one] at H
  have hMix : ν=∑ j,ENNReal.ofReal ((p j).toReal) • ν.map (fun x=>A j x+w j) := by
    simpa only [ENNReal.ofReal_toReal (hp _)] using hν
  exact (strict_norm_all_and_gap Finset.univ (fun j=>(p j).toReal) A w ν
    (fun j _=>ENNReal.toReal_nonneg) hReal hMix (support_spans_from_affine ν hSpan).1 hR hSupp
    ha hβ hβ₁
    (fun j _ x=>by rw [hA j x]; exact mul_le_mul_of_nonneg_right (hLo j) (norm_nonneg _))
    (fun j _ x=>by rw [hA j x]; exact mul_le_mul_of_nonneg_right (hHi j) (norm_nonneg _))).1

/-- The actual maximum-ball upper bound from the paper's natural
centered compact affinely spanning similarity data. -/
theorem convolution_max_ball_of_centered_ifs {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (w : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (hSpan : affineSpan ℝ ν.support=⊤)
    {t : ℝ} (ht : 0<t) (hpeak : peakHeight ν<t) (ht₁ : t<1) :
    ∃ C>0,∀ᶠ n : ℕ in Filter.atTop,∀ y : V,∀ s∈Ioc (0:ℝ) 1,
      (ConvolutionEntropy.convolutionPower ν (n+1)).real (closedBall y s)≤
        C*s^((finrank ℝ V:ℝ)-C*t^(n+1)) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) := (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  exact convolution_max_ball_upper ν p A w r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter
    hL hD (strict_from_scaled_similarity_system ν p A w r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan)
    ht hpeak ht₁

/-- Fourier large-spectrum volume has at most the claimed leading
coefficient for actual centered compact affinely spanning inputs. -/
theorem upper_spectrum_rate_of_centered_ifs {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (w : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (hSpan : affineSpan ℝ ν.support=⊤)
    (hθ : 0≤peakHeight ν) (hθ₁ : peakHeight ν<1) :
    ∀ q>Rates.rate (peakHeight ν),∀ᶠ δ : ℝ in 𝓝[>] 0,
      upperSpectrumExponent ν δ/(δ*Rates.loss δ)<q := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  have hStrict := strict_from_scaled_similarity_system ν p A w r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan
  refine normalized_spectrum_upper_from_actual_differences ν hθ hθ₁ (fun t hθt ht₁=>?_ )
  obtain ⟨C,hC,H⟩ := difference_max_ball_upper ν p A w r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter hL hD hStrict
    (hθ.trans_lt hθt) hθt ht₁
  exact ⟨C,hC,H.mono (fun _ hn=>hn 0)⟩

#print axioms strict_from_scaled_similarity_system
#print axioms upper_spectrum_rate_of_centered_ifs
#print axioms convolution_max_ball_of_centered_ifs
end PeakFlat.FractalConcentrationInputs
