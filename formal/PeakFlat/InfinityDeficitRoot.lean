import PeakFlat.MeshInfinityDimensions
import PeakFlat.DeficitRootUpper
import PeakFlat.FourierStrict

/-! The actual similarity measure's order-infinity entropy deficit has
upper mth-root rate at most the Fourier peak. At zero Fourier peak
this gives the full order-infinity conclusion in both mesh limits. -/
noncomputable section
namespace PeakFlat.InfinityDeficitRoot
open MeasureTheory Measure Filter Topology Module Finset
open PeakFlat.ActualMeshRate PeakFlat.DeficitRootUpper PeakFlat.MeshInfinityDimensions
  PeakFlat.ConvolutionEntropy PeakFlat.FourierStrict
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [CompleteSpace V] [Nontrivial V]

def lowerDimDef (ν : Measure V) (n : ℕ) : ℝ :=
  (finrank ℝ V:ℝ)-lowerInfinityDim (convolutionPower ν (n+1))

def upperDimDef (ν : Measure V) (n : ℕ) : ℝ :=
  (finrank ℝ V:ℝ)-upperInfinityDim (convolutionPower ν (n+1))

omit [CompleteSpace V] [Nontrivial V] in
theorem deficits_nonneg (ν : Measure V) [IsProbabilityMeasure ν] {Q : ℝ}
    (hQ : 0≤Q) (hSupp : ∀ᵐ x ∂ν,‖x‖≤Q) (n : ℕ) :
    0≤lowerDimDef ν n ∧ 0≤upperDimDef ν n := by
  letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
  obtain ⟨_,hLo,hUp⟩ := infinity_dim_general_bounds (convolutionPower ν (n+1))
    (mul_nonneg (by positivity) hQ) (ae_convolutionPower_norm ν Q hSupp (n+1))
  exact ⟨sub_nonneg.mpr (hLo.trans hUp),sub_nonneg.mpr hUp⟩

theorem centered_ifs_infty_root_upper {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    (hθ : 0≤peakHeight ν) :
    limsup (rootDeficit (lowerDimDef ν)) atTop≤peakHeight ν ∧
    limsup (rootDeficit (upperDimDef ν)) atTop≤peakHeight ν := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  have upper (t : ℝ) (ht : 0<t) (htP : peakHeight ν<t) (ht₁ : t<1) :=
    centered_ifs_infinity_deficit_upper ν p A b r hA hp hν ha ha₁ hβ hβ₁ hLo hHi
      hQ hSupp hCenter hSpan ht htP ht₁
  have hMap (i : Fin J) : (ν.map (fun x=>A i x+b i)) Set.univ=1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  have hMass : ∑ i,p i=1 := by
    have h := congrArg (fun μ : Measure V=>μ Set.univ) hν
    simpa only [measure_univ,Measure.finset_sum_apply,smul_apply,smul_eq_mul,hMap,mul_one] using h.symm
  have hm : ∑ i,(p i).toReal=1 := by
    rw [←ENNReal.toReal_sum (fun i _=>hp i),hMass,ENNReal.toReal_one]
  have hν' : ν=∑ i,ENNReal.ofReal (p i).toReal • ν.map (fun x=>A i x+b i) := by
    have he (i : Fin J) : ENNReal.ofReal (p i).toReal=p i := ENNReal.ofReal_toReal (hp i)
    simpa only [he] using hν
  have hPeak₁ := peakHeight_lt_one_of_affine_spanning univ
    (fun i=>(p i).toReal) A b ν (fun _ _=>ENNReal.toReal_nonneg) hm hν'
    hSpan Q.2 hSupp ha hβ hβ₁
    (fun i _ ξ=>by rw [hA i ξ]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg ξ))
    (fun i _ ξ=>by rw [hA i ξ]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg ξ))
  constructor
  · apply root_limsup_upper _ (fun n=>(deficits_nonneg ν Q.2 hSupp' n).1) hθ hPeak₁
    intro t ht ht₁
    obtain ⟨C,hC,H⟩ := upper t (hθ.trans_lt ht) ht ht₁
    exact ⟨C,hC,H.mono (fun _ h=>h.1)⟩
  · apply root_limsup_upper _ (fun n=>(deficits_nonneg ν Q.2 hSupp' n).2) hθ hPeak₁
    intro t ht ht₁
    obtain ⟨C,hC,H⟩ := upper t (hθ.trans_lt ht) ht ht₁
    exact ⟨C,hC,H.mono (fun _ h=>h.2)⟩

theorem centered_ifs_infty_root_of_zero_peak {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    (hθ : peakHeight ν=0) :
    Tendsto (rootDeficit (lowerDimDef ν)) atTop (𝓝 0) ∧
    Tendsto (rootDeficit (upperDimDef ν)) atTop (𝓝 0) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  have upper (t : ℝ) (ht : 0<t) (htP : peakHeight ν<t) (ht₁ : t<1) :=
    centered_ifs_infinity_deficit_upper ν p A b r hA hp hν ha ha₁ hβ hβ₁ hLo hHi
      hQ hSupp hCenter hSpan ht htP ht₁
  constructor
  · apply root_tends_zero _ (fun n=>(deficits_nonneg ν Q.2 hSupp' n).1)
    intro t ht ht₁
    obtain ⟨C,hC,H⟩ := upper t ht (hθ ▸ ht) ht₁
    exact ⟨C,hC,H.mono (fun _ h=>h.1)⟩
  · apply root_tends_zero _ (fun n=>(deficits_nonneg ν Q.2 hSupp' n).2)
    intro t ht ht₁
    obtain ⟨C,hC,H⟩ := upper t ht (hθ ▸ ht) ht₁
    exact ⟨C,hC,H.mono (fun _ h=>h.2)⟩

#print axioms centered_ifs_infty_root_upper
#print axioms centered_ifs_infty_root_of_zero_peak
end PeakFlat.InfinityDeficitRoot
