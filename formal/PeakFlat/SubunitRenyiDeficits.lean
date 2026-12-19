import PeakFlat.MeshSubunitDimensions
import PeakFlat.RenyiDeficitExact

/-! Uniform upper mth-root rate for positive orders below one,
and the exact root limit when the Fourier peak is zero. -/
noncomputable section
namespace PeakFlat.SubunitRenyiDeficits
open MeasureTheory Measure Filter Topology Module Finset
open PeakFlat.ActualMeshRate PeakFlat.DeficitRootUpper PeakFlat.MeshSubunitDimensions
  PeakFlat.RenyiDeficitExact PeakFlat.ConvolutionEntropy PeakFlat.FourierStrict
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [CompleteSpace V] [Nontrivial V]

theorem centered_ifs_subunit_root_bounds {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    (hθ : 0≤peakHeight ν) (order : ℝ) (hq : 0<order) (hq₁ : order<1) :
    limsup (rootDeficit (lowRenyiDef ν Q order)) atTop≤(peakHeight ν)^2 ∧
    limsup (rootDeficit (highRenyiDef ν Q order)) atTop≤(peakHeight ν)^2 ∧
    (peakHeight ν=0 → Tendsto (rootDeficit (lowRenyiDef ν Q order)) atTop (𝓝 0) ∧
      Tendsto (rootDeficit (highRenyiDef ν Q order)) atTop (𝓝 0)) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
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
  have hDefs (n : ℕ) : 0≤highRenyiDef ν Q order n ∧ highRenyiDef ν Q order n≤lowRenyiDef ν Q order n := by
    letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
    have ⟨_,h₁,h₂⟩ := subunit_dim_general_bounds (convolutionPower ν (n+1)) hq hq₁
      (ae_convolutionPower_norm ν Q hSupp' (n+1))
    exact ⟨sub_nonneg.mpr h₂,sub_le_sub_left h₁ _⟩
  have hSq₁ : (peakHeight ν)^2<1 := by nlinarith only [hPeak₁,hθ,mul_nonneg hθ (sub_nonneg.mpr hPeak₁.le)]
  have hUpper (t : ℝ) (ht : (peakHeight ν)^2<t) (ht₁ : t<1) :
      ∃ C>0,∀ᶠ n : ℕ in atTop,lowRenyiDef ν Q order n≤C*t^(n+1) ∧
        highRenyiDef ν Q order n≤C*t^(n+1) := by
    have ht₀ : 0<t := (sq_nonneg _).trans_lt ht
    have hs : Real.sqrt t^2=t := Real.sq_sqrt ht₀.le
    have hs₁ : Real.sqrt t<1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht₁)
    have hθs : peakHeight ν<Real.sqrt t := by
      by_contra! h
      exact (not_le_of_gt ht) (hs ▸ (sq_le_sq₀ (Real.sqrt_nonneg _) hθ).mpr h)
    obtain ⟨C,hC,H⟩ := centered_ifs_subunit_deficit_upper ν p A b r hA hp hν ha ha₁ hβ hβ₁
      hLo hHi hQ hSupp hCenter hSpan hq hq₁ (Real.sqrt_pos.mpr ht₀) hθs hs₁
    refine ⟨C,hC,H.mono (fun n hn=>?_ )⟩
    rw [pow_mul,hs] at hn
    exact hn
  have hL (n : ℕ) := (hDefs n).1.trans (hDefs n).2
  have hU (n : ℕ) := (hDefs n).1
  have hUpL (t : ℝ) (ht : (peakHeight ν)^2<t) (ht₁ : t<1) :
      ∃ C>0,∀ᶠ n : ℕ in atTop,lowRenyiDef ν Q order n≤C*t^(n+1) := by
    obtain ⟨C,hC,H⟩ := hUpper t ht ht₁
    exact ⟨C,hC,H.mono (fun _ h=>h.1)⟩
  have hUpU (t : ℝ) (ht : (peakHeight ν)^2<t) (ht₁ : t<1) :
      ∃ C>0,∀ᶠ n : ℕ in atTop,highRenyiDef ν Q order n≤C*t^(n+1) := by
    obtain ⟨C,hC,H⟩ := hUpper t ht ht₁
    exact ⟨C,hC,H.mono (fun _ h=>h.2)⟩
  refine ⟨root_limsup_upper _ hL (sq_nonneg _) hSq₁ hUpL,
    root_limsup_upper _ hU (sq_nonneg _) hSq₁ hUpU,?_⟩
  intro hz
  simp only [hz,zero_pow (by norm_num : (2:ℕ)≠0)] at hUpL hUpU
  exact ⟨root_tends_zero _ hL hUpL,root_tends_zero _ hU hUpU⟩

#print axioms centered_ifs_subunit_root_bounds
end PeakFlat.SubunitRenyiDeficits
