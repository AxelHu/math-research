import PeakFlat.MeshMaxMass
import PeakFlat.FractalConcentrationInputs

/-! Lower and upper order-infinity mesh dimensions of the actual
convolution powers, with the dimension-deficit upper bound
provided by their genuine maximum-ball estimate. -/
noncomputable section
namespace PeakFlat.MeshInfinityDimensions
open MeasureTheory Measure Filter Topology Metric Set Module
open PeakFlat.MeshMaxMass PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw
  PeakFlat.FractalConcentrationInputs PeakFlat.DifferenceMomentUpper PeakFlat.ConvolutionMaxUpper
  PeakFlat.ConvolutionEntropy PeakFlat.EuclideanGrid
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def infinityLog (ν : Measure V) (r : ℝ) := meshInfinityEntropy ν r/Real.log r⁻¹

def lowerInfinityDim (ν : Measure V) := liminf (infinityLog ν) (𝓝[>] 0)

def upperInfinityDim (ν : Measure V) := limsup (infinityLog ν) (𝓝[>] 0)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem tends_log_inv : Tendsto (fun r : ℝ=>Real.log r⁻¹) (𝓝[>] 0) atTop := by
  simpa only [Real.log_inv] using tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem constant_over_log_inv (B : ℝ) :
    Tendsto (fun r : ℝ=>B/Real.log r⁻¹) (𝓝[>] 0) (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp tends_log_inv).const_mul B

omit [BorelSpace V] in
theorem infinity_dim_bounds_from_entropy (ν : Measure V) {s u A B : ℝ}
    (hUpper : ∀ᶠ r : ℝ in 𝓝[>] 0,meshInfinityEntropy ν r≤u*Real.log r⁻¹+A)
    (hLower : ∀ᶠ r : ℝ in 𝓝[>] 0,s*Real.log r⁻¹-B≤meshInfinityEntropy ν r) :
    s≤lowerInfinityDim ν ∧ lowerInfinityDim ν≤upperInfinityDim ν ∧ upperInfinityDim ν≤u := by
  have hLog : ∀ᶠ r : ℝ in 𝓝[>] 0,0<Real.log r⁻¹ := tends_log_inv.eventually (eventually_gt_atTop 0)
  have hLo (q : ℝ) (hq : q<s) : ∀ᶠ r : ℝ in 𝓝[>] 0,q ≤ infinityLog ν r := by
    filter_upwards [hLog,hLower,(constant_over_log_inv B).eventually_lt_const (sub_pos.mpr hq)]
      with r hL hE hB
    have H := div_le_div_of_nonneg_right hE hL.le
    rw [sub_div,mul_div_cancel_right₀ _ hL.ne'] at H
    exact (by linarith only [hB] : q≤s-B/Real.log r⁻¹).trans H
  have hUp (q : ℝ) (hq : u<q) : ∀ᶠ r : ℝ in 𝓝[>] 0,infinityLog ν r≤q := by
    filter_upwards [hLog,hUpper,(constant_over_log_inv A).eventually_lt_const (sub_pos.mpr hq)]
      with r hL hE hA
    have H := div_le_div_of_nonneg_right hE hL.le
    rw [add_div,mul_div_cancel_right₀ _ hL.ne'] at H
    exact H.trans (by linarith only [hA] : u+A/Real.log r⁻¹≤q)
  have hL : IsBoundedUnder (·≥·) (𝓝[>] (0:ℝ)) (infinityLog ν) :=
    ⟨s-1,eventually_map.mpr (hLo (s-1) (by linarith))⟩
  have hU : IsBoundedUnder (·≤·) (𝓝[>] (0:ℝ)) (infinityLog ν) :=
    ⟨u+1,eventually_map.mpr (hUp (u+1) (by linarith))⟩
  exact ⟨(le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le _ (hUp (u+1) (by linarith))) hL).2 hLo,
    liminf_le_limsup hU hL,
    (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le _ (hLo (s-1) (by linarith))) hU).2 hUp⟩

theorem infinity_dim_bounds_from_max_ball (ν : Measure V) [IsProbabilityMeasure ν]
    {R C s : ℝ} (hR : 0≤R) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) (hC : 0<C)
    (hBall : ∀ y : V,∀ ρ∈Ioc (0:ℝ) 1,ν.real (closedBall y ρ)≤C*ρ^s) :
    s≤lowerInfinityDim ν ∧ lowerInfinityDim ν≤upperInfinityDim ν ∧ upperInfinityDim ν≤finrank ℝ V := by
  obtain ⟨A,hA⟩ := entropy_upper_from_occupied ν hR hBound
  obtain ⟨B,hB⟩ := entropy_lower_from_max_ball ν R hBound hC hBall
  have hS : ∀ᶠ r : ℝ in 𝓝[>] 0,r∈Ioc (0:ℝ) 1 := by
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin),
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)]
      with r h₁ h₂ using ⟨h₁,h₂.le⟩
  exact infinity_dim_bounds_from_entropy ν (hS.mono hA) hB

theorem infinity_dim_general_bounds (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    0≤lowerInfinityDim ν ∧ lowerInfinityDim ν≤upperInfinityDim ν ∧ upperInfinityDim ν≤finrank ℝ V :=
  infinity_dim_bounds_from_max_ball ν hR hBound zero_lt_one (s:=0)
    (fun y ρ _=>by simpa only [Real.rpow_zero,one_mul] using (measureReal_le_one (μ:=ν) (s:=closedBall y ρ)))

theorem centered_ifs_infinity_deficit_upper [CompleteSpace V] [Nontrivial V] {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    {t : ℝ} (ht : 0<t) (htθ : peakHeight ν<t) (ht₁ : t<1) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,
      (finrank ℝ V:ℝ)-lowerInfinityDim (convolutionPower ν (n+1))≤C*t^(n+1) ∧
      (finrank ℝ V:ℝ)-upperInfinityDim (convolutionPower ν (n+1))≤C*t^(n+1) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  have hStrict := strict_from_scaled_similarity_system ν p A b r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan
  obtain ⟨C,hC,H⟩ := convolution_max_ball_upper ν p A b r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter hL hD hStrict
    ht htθ ht₁
  refine ⟨C,hC,H.mono (fun n hn=>?_ )⟩
  letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
  obtain ⟨h₁,h₂,_⟩ := infinity_dim_bounds_from_max_ball (convolutionPower ν (n+1))
    (by positivity : 0≤((n+1:ℕ):ℝ)*(Q:ℝ)) (ae_convolutionPower_norm ν Q hSupp' (n+1)) hC hn
  constructor <;> linarith only [h₁,h₂]

#print axioms centered_ifs_infinity_deficit_upper
end PeakFlat.MeshInfinityDimensions
