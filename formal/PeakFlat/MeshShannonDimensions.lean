import PeakFlat.MeshShannonCollision
import PeakFlat.FractalConcentrationInputs

/-! Actual lower and upper Shannon mesh dimensions, with the
uniform deficit bound from the genuine two-sample coincidence law. -/
noncomputable section
namespace PeakFlat.MeshShannonDimensions
open MeasureTheory Measure Filter Topology Metric Set Module
open PeakFlat.MeshShannonCollision PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw
  PeakFlat.FractalConcentrationInputs PeakFlat.DifferenceMomentUpper
  PeakFlat.ConvolutionEntropy PeakFlat.EuclideanGrid PeakFlat.FourierCollision
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def shannonLog (ν : Measure V) (R r : ℝ) := meshEntropy ν R r/Real.log r⁻¹

def shannonLowerDim (ν : Measure V) (R : ℝ) := liminf (shannonLog ν R) (𝓝[>] 0)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem tends_log_inv : Tendsto (fun r : ℝ=>Real.log r⁻¹) (𝓝[>] 0) atTop := by
  simpa only [Real.log_inv] using tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem constant_over_log_inv (B : ℝ) :
    Tendsto (fun r : ℝ=>B/Real.log r⁻¹) (𝓝[>] 0) (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp tends_log_inv).const_mul B

omit [BorelSpace V] in
theorem shannon_dim_bounds_from_entropy (ν : Measure V) {R s u A B : ℝ}
    (hUpper : ∀ᶠ r : ℝ in 𝓝[>] 0,meshEntropy ν R r≤u*Real.log r⁻¹+A)
    (hLower : ∀ᶠ r : ℝ in 𝓝[>] 0,s*Real.log r⁻¹-B≤meshEntropy ν R r) :
    s≤shannonLowerDim ν R ∧ shannonLowerDim ν R≤shannonUpperDim ν R ∧ shannonUpperDim ν R≤u := by
  have hLog : ∀ᶠ r : ℝ in 𝓝[>] 0,0<Real.log r⁻¹ := tends_log_inv.eventually (eventually_gt_atTop 0)
  have hLo (q : ℝ) (hq : q<s) : ∀ᶠ r : ℝ in 𝓝[>] 0,q ≤ shannonLog ν R r := by
    filter_upwards [hLog,hLower,(constant_over_log_inv B).eventually_lt_const (sub_pos.mpr hq)]
      with r hL hE hB
    have H := div_le_div_of_nonneg_right hE hL.le
    rw [sub_div,mul_div_cancel_right₀ _ hL.ne'] at H
    exact (by linarith only [hB] : q≤s-B/Real.log r⁻¹).trans H
  have hUp (q : ℝ) (hq : u<q) : ∀ᶠ r : ℝ in 𝓝[>] 0,shannonLog ν R r≤q := by
    filter_upwards [hLog,hUpper,(constant_over_log_inv A).eventually_lt_const (sub_pos.mpr hq)]
      with r hL hE hA
    have H := div_le_div_of_nonneg_right hE hL.le
    rw [add_div,mul_div_cancel_right₀ _ hL.ne'] at H
    exact H.trans (by linarith only [hA] : u+A/Real.log r⁻¹≤q)
  have hL : IsBoundedUnder (·≥·) (𝓝[>] (0:ℝ)) (shannonLog ν R) :=
    ⟨s-1,eventually_map.mpr (hLo (s-1) (by linarith))⟩
  have hU : IsBoundedUnder (·≤·) (𝓝[>] (0:ℝ)) (shannonLog ν R) :=
    ⟨u+1,eventually_map.mpr (hUp (u+1) (by linarith))⟩
  exact ⟨(le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le _ (hUp (u+1) (by linarith))) hL).2 hLo,
    liminf_le_limsup hU hL,
    (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le _ (hLo (s-1) (by linarith))) hU).2 hUp⟩

theorem shannon_dim_bounds_from_pair_ball (ν : Measure V) [IsProbabilityMeasure ν]
    {R C s : ℝ} (hBound : ∀ᵐ x ∂ν,‖x‖≤R) (hC : 0<C)
    (hBall : ∀ ρ∈Ioc (0:ℝ) 1,(differenceLaw ν).real (closedBall (0:V) ρ)≤C*ρ^s) :
    s≤shannonLowerDim ν R ∧ shannonLowerDim ν R≤shannonUpperDim ν R ∧ shannonUpperDim ν R≤finrank ℝ V := by
  obtain ⟨A,hA⟩ := shannon_entropy_ambient ν hBound
  obtain ⟨B,hB⟩ := shannon_entropy_from_pair_ball ν hBound hC hBall
  have hS : ∀ᶠ r : ℝ in 𝓝[>] 0,r∈Ioc (0:ℝ) 1 := by
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin),
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)]
      with r h₁ h₂ using ⟨h₁,h₂.le⟩
  exact shannon_dim_bounds_from_entropy ν (hS.mono hA) hB

theorem shannon_dim_general_bounds (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    0≤shannonLowerDim ν R ∧ shannonLowerDim ν R≤shannonUpperDim ν R ∧ shannonUpperDim ν R≤finrank ℝ V :=
  shannon_dim_bounds_from_pair_ball ν hBound zero_lt_one (s:=0)
    (fun ρ _=>by simpa only [Real.rpow_zero,one_mul] using
      (measureReal_le_one (μ:=differenceLaw ν) (s:=closedBall (0:V) ρ)))

theorem centered_ifs_shannon_deficit_upper [CompleteSpace V] [Nontrivial V] {J : ℕ}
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
      (finrank ℝ V:ℝ)-shannonLowerDim (convolutionPower ν (n+1)) (((n+1:ℕ):ℝ)*(Q:ℝ))≤C*t^(2*(n+1)) ∧
      (finrank ℝ V:ℝ)-shannonUpperDim (convolutionPower ν (n+1)) (((n+1:ℕ):ℝ)*(Q:ℝ))≤C*t^(2*(n+1)) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  have hStrict := strict_from_scaled_similarity_system ν p A b r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan
  obtain ⟨C,hC,H⟩ := difference_max_ball_upper ν p A b r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter hL hD hStrict
    ht htθ ht₁
  refine ⟨C,hC,H.mono (fun n hn=>?_ )⟩
  letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
  obtain ⟨h₁,h₂,_⟩ := shannon_dim_bounds_from_pair_ball (convolutionPower ν (n+1))
    (ae_convolutionPower_norm ν Q hSupp' (n+1)) hC (hn 0)
  constructor <;> linarith only [h₁,h₂]

#print axioms centered_ifs_shannon_deficit_upper
end PeakFlat.MeshShannonDimensions
