import PeakFlat.MeshShannonDimensions
import PeakFlat.DeficitRootUpper
import PeakFlat.FourierStrict

/-! The Shannon (order one) part of Peak–Flat: both actual mesh
dimension deficits have precisely the Fourier peak squared as
their limiting mth-root rate. No localized-clock hypothesis is
needed for the order-one result. -/
noncomputable section
namespace PeakFlat.ShannonDeficitExact
open MeasureTheory Measure Filter Topology Module Finset
open PeakFlat.ActualMeshRate PeakFlat.DeficitRootUpper PeakFlat.MeshShannonDimensions
  PeakFlat.ConvolutionEntropy PeakFlat.FourierStrict
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [CompleteSpace V] [Nontrivial V]

def lowShannonDef (ν : Measure V) (Q : ℝ) (n : ℕ) : ℝ :=
  (finrank ℝ V:ℝ)-shannonLowerDim (convolutionPower ν (n+1)) (((n+1:ℕ):ℝ)*Q)

def highShannonDef (ν : Measure V) (Q : ℝ) (n : ℕ) : ℝ :=
  (finrank ℝ V:ℝ)-shannonUpperDim (convolutionPower ν (n+1)) (((n+1:ℕ):ℝ)*Q)

theorem centered_ifs_shannon_root_exact {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    (hθ : 0≤peakHeight ν) :
    Tendsto (rootDeficit (lowShannonDef ν Q)) atTop (𝓝 ((peakHeight ν)^2)) ∧
    Tendsto (rootDeficit (highShannonDef ν Q)) atTop (𝓝 ((peakHeight ν)^2)) := by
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
  have hDefs (n : ℕ) : 0≤highShannonDef ν Q n ∧ highShannonDef ν Q n≤lowShannonDef ν Q n := by
    letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
    have ⟨_,h₁,h₂⟩ := shannon_dim_general_bounds (convolutionPower ν (n+1))
      (ae_convolutionPower_norm ν Q hSupp' (n+1))
    exact ⟨sub_nonneg.mpr h₂,sub_le_sub_left h₁ _⟩
  have hSq₁ : (peakHeight ν)^2<1 := by nlinarith only [hPeak₁,hθ,mul_nonneg hθ (sub_nonneg.mpr hPeak₁.le)]
  have hUpper (t : ℝ) (ht : (peakHeight ν)^2<t) (ht₁ : t<1) :
      ∃ C>0,∀ᶠ n : ℕ in atTop,lowShannonDef ν Q n≤C*t^(n+1) ∧
        highShannonDef ν Q n≤C*t^(n+1) := by
    have ht₀ : 0<t := (sq_nonneg _).trans_lt ht
    have hs : Real.sqrt t^2=t := Real.sq_sqrt ht₀.le
    have hs₁ : Real.sqrt t<1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht₁)
    have hθs : peakHeight ν<Real.sqrt t := by
      by_contra! h
      exact (not_le_of_gt ht) (hs ▸ (sq_le_sq₀ (Real.sqrt_nonneg _) hθ).mpr h)
    obtain ⟨C,hC,H⟩ := centered_ifs_shannon_deficit_upper ν p A b r hA hp hν ha ha₁ hβ hβ₁
      hLo hHi hQ hSupp hCenter hSpan (Real.sqrt_pos.mpr ht₀) hθs hs₁
    refine ⟨C,hC,H.mono (fun n hn=>?_ )⟩
    rw [pow_mul,hs] at hn
    exact hn
  have hBothLow : ∀ q<(peakHeight ν)^2,∀ᶠ n : ℕ in atTop,
      q<rootDeficit (highShannonDef ν Q) n ∧ q<rootDeficit (lowShannonDef ν Q) n := by
    intro q hq
    rcases eq_or_lt_of_le hθ with hz|hpos
    · have hq₀ : q<0 := by simpa only [←hz,zero_pow (by norm_num : (2:ℕ)≠0)] using hq
      exact Eventually.of_forall (fun n=>⟨hq₀.trans_le (Real.rpow_nonneg (hDefs n).1 _),
        hq₀.trans_le (Real.rpow_nonneg ((hDefs n).1.trans (hDefs n).2) _)⟩)
    · obtain ⟨κ,hκ,hκB⟩ := convolution_shannon_dimension_deficit univ
        (fun i=>(p i).toReal) A b ν (fun _ _=>ENNReal.toReal_nonneg) hm hν'
        Q.2 hSupp' ha hβ hβ₁
        (fun i _ ξ=>by rw [hA i ξ]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg ξ))
        (fun i _ ξ=>by rw [hA i ξ]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg ξ)) hpos
      have hκ' (n : ℕ) : κ*((peakHeight ν)^2)^(n+1)≤highShannonDef ν Q n := by
        rw [←pow_mul]
        exact hκB (n+1)
      have hL := root_eventual_lower (highShannonDef ν Q) hκ (pow_pos hpos 2)
        (Eventually.of_forall hκ') q hq
      filter_upwards [hL] with n hn
      have H : rootDeficit (highShannonDef ν Q) n≤rootDeficit (lowShannonDef ν Q) n :=
        Real.rpow_le_rpow (hDefs n).1 (hDefs n).2 (inv_nonneg.mpr (by positivity : (0:ℝ)≤((n+1:ℕ):ℝ)))
      exact ⟨hn,hn.trans_le H⟩
  refine ⟨tendsto_order.mpr ⟨fun q hq=>(hBothLow q hq).mono (fun _ h=>h.2),?_⟩,
    tendsto_order.mpr ⟨fun q hq=>(hBothLow q hq).mono (fun _ h=>h.1),?_⟩⟩
  · exact root_eventual_upper _ (fun n=>(hDefs n).1.trans (hDefs n).2) (sq_nonneg _) hSq₁
      (fun t ht ht₁=>by obtain ⟨C,hC,H⟩ := hUpper t ht ht₁; exact ⟨C,hC,H.mono (fun _ h=>h.1)⟩)
  · exact root_eventual_upper _ (fun n=>(hDefs n).1) (sq_nonneg _) hSq₁
      (fun t ht ht₁=>by obtain ⟨C,hC,H⟩ := hUpper t ht ht₁; exact ⟨C,hC,H.mono (fun _ h=>h.2)⟩)

#print axioms centered_ifs_shannon_root_exact
end PeakFlat.ShannonDeficitExact
