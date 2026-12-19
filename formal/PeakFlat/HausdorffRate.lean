import PeakFlat.ConvolutionHausdorffLower
import PeakFlat.DeficitRootUpper
import PeakFlat.FourierStrict

/-! The actual lower and upper Hausdorff dimensions of a probability
are infima over positive-mass and full-mass sets respectively.
The dyadic coincidence estimate supplies the upper deficit root
bound for both; at a zero Fourier peak it gives the exact limit. -/
noncomputable section
namespace PeakFlat.HausdorffRate
open MeasureTheory Measure Filter Topology Metric Set Module
open PeakFlat.ConvolutionHausdorffLower PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw
  PeakFlat.ConvolutionEntropy PeakFlat.DeficitRootUpper PeakFlat.FourierStrict
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def hausdorffLowerDim (ν : Measure V) :=
  sInf ((fun S : Set V => (dimH S).toReal) '' {S : Set V | 0<ν S})

def hausdorffUpperDim (ν : Measure V) :=
  sInf ((fun S : Set V => (dimH S).toReal) '' {S : Set V | ν S=1})

omit [BorelSpace V] in
theorem hausdorff_dim_bounds (ν : Measure V) [IsProbabilityMeasure ν] {s : ℝ}
    (hPos : ∀ S : Set V,0<ν S → s≤(dimH S).toReal) :
    s≤hausdorffLowerDim ν ∧ hausdorffLowerDim ν≤hausdorffUpperDim ν ∧
      hausdorffUpperDim ν≤finrank ℝ V := by
  let U := (fun S : Set V => (dimH S).toReal) '' {S : Set V | 0<ν S}
  let W := (fun S : Set V => (dimH S).toReal) '' {S : Set V | ν S=1}
  have hU : (dimH (univ : Set V)).toReal∈U := ⟨univ,by simpa only [mem_setOf_eq,measure_univ] using
    (zero_lt_one : (0:ℝ≥0∞)<1),rfl⟩
  have hW : (dimH (univ : Set V)).toReal∈W :=
    ⟨univ,by simp only [mem_setOf_eq,measure_univ],rfl⟩
  have hUs : ∀ y∈U,s≤y := by
    rintro _ ⟨S,hS,rfl⟩
    exact hPos S hS
  have hUb : BddBelow U := ⟨s,hUs⟩
  have hWS : W⊆U := by
    rintro _ ⟨S,hS,rfl⟩
    exact ⟨S,show 0<ν S from hS ▸ zero_lt_one,rfl⟩
  refine ⟨le_csInf ⟨_,hU⟩ hUs,csInf_le_csInf hUb ⟨_,hW⟩ hWS,?_⟩
  have H := csInf_le (hUb.mono hWS) hW
  rw [Real.dimH_univ_eq_finrank,ENNReal.toReal_natCast] at H
  exact H

def lowHausdorffDef (ν : Measure V) (n : ℕ) : ℝ :=
  (finrank ℝ V:ℝ)-hausdorffLowerDim (convolutionPower ν (n+1))

def highHausdorffDef (ν : Measure V) (n : ℕ) : ℝ :=
  (finrank ℝ V:ℝ)-hausdorffUpperDim (convolutionPower ν (n+1))

variable [Nontrivial V]
theorem centered_ifs_hausdorff_root_bounds {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    (hθ : 0≤peakHeight ν) :
    limsup (rootDeficit (lowHausdorffDef ν)) atTop≤(peakHeight ν)^2 ∧
    limsup (rootDeficit (highHausdorffDef ν)) atTop≤(peakHeight ν)^2 ∧
    (peakHeight ν=0 → Tendsto (rootDeficit (lowHausdorffDef ν)) atTop (𝓝 0) ∧
      Tendsto (rootDeficit (highHausdorffDef ν)) atTop (𝓝 0)) := by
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
  have hPeak₁ := peakHeight_lt_one_of_affine_spanning Finset.univ
    (fun i=>(p i).toReal) A b ν (fun _ _=>ENNReal.toReal_nonneg) hm hν'
    hSpan Q.2 hSupp ha hβ hβ₁
    (fun i _ ξ=>by rw [hA i ξ]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg ξ))
    (fun i _ ξ=>by rw [hA i ξ]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg ξ))
  have hDefs (n : ℕ) : 0≤highHausdorffDef ν n ∧ highHausdorffDef ν n≤lowHausdorffDef ν n := by
    letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
    have ⟨_,h₁,h₂⟩ := hausdorff_dim_bounds (convolutionPower ν (n+1)) (s:=0)
      (fun _ _=>ENNReal.toReal_nonneg)
    exact ⟨sub_nonneg.mpr h₂,sub_le_sub_left h₁ _⟩
  have hSq₁ : (peakHeight ν)^2<1 := by nlinarith only [hPeak₁,hθ,mul_nonneg hθ (sub_nonneg.mpr hPeak₁.le)]
  have hUpper (t : ℝ) (ht : (peakHeight ν)^2<t) (ht₁ : t<1) :
      ∃ C>0,∀ᶠ n : ℕ in atTop,lowHausdorffDef ν n≤C*t^(n+1) ∧
        highHausdorffDef ν n≤C*t^(n+1) := by
    have ht₀ : 0<t := (sq_nonneg _).trans_lt ht
    have hs : Real.sqrt t^2=t := Real.sq_sqrt ht₀.le
    have hs₁ : Real.sqrt t<1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht₁)
    have hθs : peakHeight ν<Real.sqrt t := by
      by_contra! h
      exact (not_le_of_gt ht) (hs ▸ (sq_le_sq₀ (Real.sqrt_nonneg _) hθ).mpr h)
    obtain ⟨C,hC,H⟩ := centered_ifs_positive_set_hausdorff_lower ν p A b r hA hp hν ha ha₁ hβ hβ₁
      hLo hHi hQ hSupp hCenter hSpan (Real.sqrt_pos.mpr ht₀) hθs hs₁
    refine ⟨C,hC,H.mono (fun n hn=>?_ )⟩
    simp only [pow_mul,hs] at hn
    letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
    have ⟨h₁,h₂,_⟩ := hausdorff_dim_bounds (convolutionPower ν (n+1)) hn
    change _-hausdorffLowerDim _≤_ ∧ _-hausdorffUpperDim _≤_
    constructor <;> linarith only [h₁,h₂]
  have hL (n : ℕ) := (hDefs n).1.trans (hDefs n).2
  have hU (n : ℕ) := (hDefs n).1
  have hUpL (t : ℝ) (ht : (peakHeight ν)^2<t) (ht₁ : t<1) :
      ∃ C>0,∀ᶠ n : ℕ in atTop,lowHausdorffDef ν n≤C*t^(n+1) := by
    obtain ⟨C,hC,H⟩ := hUpper t ht ht₁
    exact ⟨C,hC,H.mono (fun _ h=>h.1)⟩
  have hUpU (t : ℝ) (ht : (peakHeight ν)^2<t) (ht₁ : t<1) :
      ∃ C>0,∀ᶠ n : ℕ in atTop,highHausdorffDef ν n≤C*t^(n+1) := by
    obtain ⟨C,hC,H⟩ := hUpper t ht ht₁
    exact ⟨C,hC,H.mono (fun _ h=>h.2)⟩
  refine ⟨root_limsup_upper _ hL (sq_nonneg _) hSq₁ hUpL,
    root_limsup_upper _ hU (sq_nonneg _) hSq₁ hUpU,?_⟩
  intro hz
  simp only [hz,zero_pow (by norm_num : (2:ℕ)≠0)] at hUpL hUpU
  exact ⟨root_tends_zero _ hL hUpL,root_tends_zero _ hU hUpU⟩

#print axioms hausdorff_dim_bounds
#print axioms centered_ifs_hausdorff_root_bounds
end PeakFlat.HausdorffRate
