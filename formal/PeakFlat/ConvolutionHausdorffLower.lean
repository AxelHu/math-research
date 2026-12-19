import PeakFlat.HausdorffFromDyadic
import PeakFlat.FractalConcentrationInputs

/-! The true pair law gives a uniform lower Hausdorff dimension for
every positive-measure set of a convolution power. The exponent
loss is \(C t^{2m}\), as for the finite Rényi dimensions. -/
noncomputable section
namespace PeakFlat.ConvolutionHausdorffLower
open MeasureTheory Measure Filter Topology Metric Set Module
open PeakFlat.HausdorffFromDyadic PeakFlat.FractalConcentrationInputs PeakFlat.DifferenceMomentUpper
  PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw PeakFlat.ConvolutionEntropy PeakFlat.FourierCollision
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem positive_set_dimH_toReal_of_pair_ball (ν : Measure V) [IsProbabilityMeasure ν]
    (S : Set V) (hS : 0<ν S) {C t : ℝ} (hC : 0≤C)
    (hBall : ∀ r∈Ioc (0:ℝ) 1,(differenceLaw ν).real (closedBall (0:V) r)≤C*r^t) :
    t≤(dimH S).toReal := by
  have hDimFin : dimH S≠⊤ :=
    ((dimH_mono (subset_univ S)).trans_lt (by rw [Real.dimH_univ_eq_finrank]; exact ENNReal.natCast_lt_top _)).ne
  by_contra! h
  let s : ℝ≥0 := ⟨((dimH S).toReal+t)/2,by linarith [ENNReal.toReal_nonneg (a:=dimH S)]⟩
  have hs : (s:ℝ)<t := by dsimp [s]; linarith
  have H := dimH_positive_of_difference_cap ν S hS s hs hC hBall
  have H' := ENNReal.toReal_mono hDimFin H
  rw [ENNReal.coe_toReal] at H'
  dsimp [s] at H'
  linarith

theorem centered_ifs_positive_set_hausdorff_lower [Nontrivial V] {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (hSpan : affineSpan ℝ ν.support=⊤)
    {t : ℝ} (ht : 0<t) (htθ : peakHeight ν<t) (ht₁ : t<1) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ S : Set V,0<convolutionPower ν (n+1) S →
      (finrank ℝ V:ℝ)-C*t^(2*(n+1))≤(dimH S).toReal := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  have hStrict := strict_from_scaled_similarity_system ν p A b r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan
  obtain ⟨C,hC,H⟩ := difference_max_ball_upper ν p A b r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter hL hD hStrict
    ht htθ ht₁
  refine ⟨C,hC,H.mono ?_⟩
  intro n hn S hS
  letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
  exact positive_set_dimH_toReal_of_pair_ball _ S hS hC.le (hn 0)

#print axioms centered_ifs_positive_set_hausdorff_lower
end PeakFlat.ConvolutionHausdorffLower
