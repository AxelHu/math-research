import PeakFlat.MeshRenyiCollision
import PeakFlat.FractalConcentrationInputs

/-! Deficit upper bounds for the true lower/upper mesh dimensions
at each real Rényi order above one. -/
noncomputable section
namespace PeakFlat.MeshRenyiDimensions
open MeasureTheory Measure Filter Topology Metric Set Module
open PeakFlat.MeshRenyiCollision PeakFlat.MeshShannonCollision PeakFlat.ActualMeshRate
  PeakFlat.ActualFourierLaw PeakFlat.FractalConcentrationInputs PeakFlat.DifferenceMomentUpper
  PeakFlat.ConvolutionEntropy PeakFlat.FourierCollision PeakFlat.MultiCollisionCap PeakFlat.MultiCollisionLaw
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]

def renyiLog (ν : Measure V) (R order r : ℝ) := meshRenyi ν R r order/Real.log r⁻¹

def renyiLowerDim (ν : Measure V) (R order : ℝ) := liminf (renyiLog ν R order) (𝓝[>] 0)

def renyiUpperDim (ν : Measure V) (R order : ℝ) := limsup (renyiLog ν R order) (𝓝[>] 0)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem tends_log_inv : Tendsto (fun r : ℝ=>Real.log r⁻¹) (𝓝[>] 0) atTop := by
  simpa only [Real.log_inv] using tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem constant_over_log_inv (B : ℝ) :
    Tendsto (fun r : ℝ=>B/Real.log r⁻¹) (𝓝[>] 0) (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp tends_log_inv).const_mul B

omit [CompleteSpace V] [BorelSpace V] in
theorem renyi_dim_bounds_from_entropy (ν : Measure V) {R order s u A B : ℝ}
    (hUpper : ∀ᶠ r : ℝ in 𝓝[>] 0,meshRenyi ν R r order≤u*Real.log r⁻¹+A)
    (hLower : ∀ᶠ r : ℝ in 𝓝[>] 0,s*Real.log r⁻¹-B≤meshRenyi ν R r order) :
    s≤renyiLowerDim ν R order ∧ renyiLowerDim ν R order≤renyiUpperDim ν R order ∧ renyiUpperDim ν R order≤u := by
  have hLog : ∀ᶠ r : ℝ in 𝓝[>] 0,0<Real.log r⁻¹ := tends_log_inv.eventually (eventually_gt_atTop 0)
  have hLo (q : ℝ) (hq : q<s) : ∀ᶠ r : ℝ in 𝓝[>] 0,q ≤ renyiLog ν R order r := by
    filter_upwards [hLog,hLower,(constant_over_log_inv B).eventually_lt_const (sub_pos.mpr hq)]
      with r hL hE hB
    have H := div_le_div_of_nonneg_right hE hL.le
    rw [sub_div,mul_div_cancel_right₀ _ hL.ne'] at H
    exact (by linarith only [hB] : q≤s-B/Real.log r⁻¹).trans H
  have hUp (q : ℝ) (hq : u<q) : ∀ᶠ r : ℝ in 𝓝[>] 0,renyiLog ν R order r≤q := by
    filter_upwards [hLog,hUpper,(constant_over_log_inv A).eventually_lt_const (sub_pos.mpr hq)]
      with r hL hE hA
    have H := div_le_div_of_nonneg_right hE hL.le
    rw [add_div,mul_div_cancel_right₀ _ hL.ne'] at H
    exact H.trans (by linarith only [hA] : u+A/Real.log r⁻¹≤q)
  have hL : IsBoundedUnder (·≥·) (𝓝[>] (0:ℝ)) (renyiLog ν R order) :=
    ⟨s-1,eventually_map.mpr (hLo (s-1) (by linarith))⟩
  have hU : IsBoundedUnder (·≤·) (𝓝[>] (0:ℝ)) (renyiLog ν R order) :=
    ⟨u+1,eventually_map.mpr (hUp (u+1) (by linarith))⟩
  exact ⟨(le_liminf_iff' (isCoboundedUnder_ge_of_eventually_le _ (hUp (u+1) (by linarith))) hL).2 hLo,
    liminf_le_limsup hU hL,
    (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le _ (hLo (s-1) (by linarith))) hU).2 hUp⟩

omit [CompleteSpace V] in
theorem renyi_dim_general_bounds (ν : Measure V) [IsProbabilityMeasure ν] {R order : ℝ}
    (hq : 1<order) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    0≤renyiLowerDim ν R order ∧ renyiLowerDim ν R order≤renyiUpperDim ν R order ∧
      renyiUpperDim ν R order≤finrank ℝ V := by
  obtain ⟨A,hA⟩ := shannon_entropy_ambient ν hBound
  have hS : ∀ᶠ r : ℝ in 𝓝[>] 0,r∈Ioc (0:ℝ) 1 := by
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin),
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)]
      with r h₁ h₂ using ⟨h₁,h₂.le⟩
  apply renyi_dim_bounds_from_entropy (A:=A) (B:=0)
  · exact hS.mono (fun r hr=>(mesh_renyi_le_shannon ν hr.1 hq hBound).trans (hA r hr))
  · filter_upwards [hS] with r hr
    simpa only [zero_mul,sub_zero] using mesh_renyi_nonneg ν R r hq
      (PeakFlat.MeshMaxMass.occupied_probability_sum ν hr.1 hBound)

theorem renyi_dim_bounds_from_multi_ball (ν : Measure V) [IsProbabilityMeasure ν] {R C s order : ℝ}
    (hq : 1<order) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) (hC : 0<C) (k : ℕ) (hk : 0<k)
    (hkq : order≤(k:ℝ)+1)
    (hBall : ∀ ρ∈Ioc (0:ℝ) 1,
      (multiDifference ν k).real (closedBall (0:PeakFlat.MultiCollisionBlocks.Output k V) ρ)≤C*ρ^s) :
    s/(k:ℝ)≤renyiLowerDim ν R order ∧ renyiLowerDim ν R order≤renyiUpperDim ν R order ∧
      renyiUpperDim ν R order≤finrank ℝ V := by
  obtain ⟨A,hA⟩ := shannon_entropy_ambient ν hBound
  obtain ⟨B,hB⟩ := integer_renyi_entropy_from_multi_ball ν hBound hC k hk hBall
  have hS : ∀ᶠ r : ℝ in 𝓝[>] 0,r∈Ioc (0:ℝ) 1 := by
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin),
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)]
      with r h₁ h₂ using ⟨h₁,h₂.le⟩
  apply renyi_dim_bounds_from_entropy (A:=A) (B:=B)
  · exact hS.mono (fun r hr=>(mesh_renyi_le_shannon ν hr.1 hq hBound).trans (hA r hr))
  · filter_upwards [hS,hB] with r hr hR
    exact hR.trans (mesh_renyi_antitone ν hr.1 hq hkq hBound)

omit [CompleteSpace V] in
theorem centered_ifs_renyi_deficit_upper [CompleteSpace V] [Nontrivial V] {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    (order : ℝ) (hq : 1<order) {t : ℝ} (ht : 0<t) (htθ : peakHeight ν<t) (ht₁ : t<1) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,
      (finrank ℝ V:ℝ)-renyiLowerDim (convolutionPower ν (n+1)) (((n+1:ℕ):ℝ)*(Q:ℝ)) order≤C*t^(2*(n+1)) ∧
      (finrank ℝ V:ℝ)-renyiUpperDim (convolutionPower ν (n+1)) (((n+1:ℕ):ℝ)*(Q:ℝ)) order≤C*t^(2*(n+1)) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  have hStrict := strict_from_scaled_similarity_system ν p A b r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan
  let k := ⌈order⌉₊
  have hk : 0<k := Nat.ceil_pos.mpr (zero_lt_one.trans hq)
  have hkq : order≤(k:ℝ)+1 := (Nat.le_ceil order).trans (le_add_of_nonneg_right zero_le_one)
  have hk0 : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨C,hC,H⟩ := actual_multi_collision_max_ball k hk ν p A b r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter hL hD hStrict
    ht htθ ht₁
  refine ⟨C/(k:ℝ),div_pos hC hk0,H.mono (fun n hn=>?_ )⟩
  letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
  obtain ⟨h₁,h₂,_⟩ := renyi_dim_bounds_from_multi_ball (convolutionPower ν (n+1)) hq
    (ae_convolutionPower_norm ν Q hSupp' (n+1)) hC k hk hkq (hn 0)
  have hE : ((k:ℝ)*finrank ℝ V-C*t^(2*(n+1)))/(k:ℝ)=
      (finrank ℝ V:ℝ)-(C/(k:ℝ))*t^(2*(n+1)) := by field_simp
  rw [hE] at h₁
  constructor <;> linarith only [h₁,h₂]

#print axioms centered_ifs_renyi_deficit_upper
end PeakFlat.MeshRenyiDimensions
