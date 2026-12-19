import PeakFlat.SubunitRenyiOrders
import PeakFlat.MeshRenyiDimensions

/-! Deficit upper bounds for the actual mesh dimensions at all
positive Rényi orders below one, from the genuine pair law. -/
noncomputable section
namespace PeakFlat.MeshSubunitDimensions
open MeasureTheory Measure Filter Topology Metric Set Module
open PeakFlat.MeshRenyiCollision PeakFlat.MeshRenyiDimensions PeakFlat.MeshShannonCollision
  PeakFlat.MeshMaxMass PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw
  PeakFlat.FractalConcentrationInputs PeakFlat.DifferenceMomentUpper
  PeakFlat.ConvolutionEntropy PeakFlat.EuclideanGrid PeakFlat.FourierCollision
  PeakFlat.SubunitRenyiOrders PeakFlat.FiniteRenyiOrders
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem subunit_entropy_ambient (ν : Measure V) [IsProbabilityMeasure ν] {R order : ℝ}
    (hq : 0<order) (hq₁ : order<1)
    (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    ∃ C : ℝ,∀ r∈Ioc (0:ℝ) 1,meshRenyi ν R r order≤(finrank ℝ V:ℝ)*Real.log r⁻¹+C := by
  let C := volume.real (closedBall (0:V) (R+2*distConstant V))
  refine ⟨Real.log C,?_⟩
  intro r hr
  let B := occupied ν R r
  let p (z : Addr V) := ν.real (mesh r z)
  have hm := occupied_probability_sum ν hr.1 hBound
  have hB : 0<(B.card:ℝ) := by
    by_contra! h
    have he : B.card=0 := Nat.le_zero.mp (by exact_mod_cast h)
    rw [show occupied ν R r=B from rfl,Finset.card_eq_zero.mp he,Finset.sum_empty] at hm
    exact zero_ne_one hm
  have hU : (B.card:ℝ)*r^finrank ℝ V≤C := occupied_card_volume ν hr.1 hr.2 hBound
  have H := Real.log_le_log (mul_pos hB (pow_pos hr.1 _)) hU
  rw [Real.log_mul hB.ne' (pow_pos hr.1 _).ne',Real.log_pow] at H
  have hTest := subunit_renyi_le_log_card B p hq hq₁ (fun z hz=>occupied_positive ν hz) hm
  change renyi B p order≤_
  rw [Real.log_inv]
  linarith only [H,hTest]

theorem subunit_dim_bounds_from_pair_ball (ν : Measure V) [IsProbabilityMeasure ν]
    {R C s order : ℝ} (hq : 0<order) (hq₁ : order<1) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) (hC : 0<C)
    (hBall : ∀ ρ∈Ioc (0:ℝ) 1,(differenceLaw ν).real (closedBall (0:V) ρ)≤C*ρ^s) :
    s≤renyiLowerDim ν R order ∧ renyiLowerDim ν R order≤renyiUpperDim ν R order ∧ renyiUpperDim ν R order≤finrank ℝ V := by
  obtain ⟨A,hA⟩ := subunit_entropy_ambient ν hq hq₁ hBound
  obtain ⟨B,hB⟩ := shannon_entropy_from_pair_ball ν hBound hC hBall
  have hS : ∀ᶠ r : ℝ in 𝓝[>] 0,r∈Ioc (0:ℝ) 1 := by
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin),
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)]
      with r h₁ h₂ using ⟨h₁,h₂.le⟩
  refine renyi_dim_bounds_from_entropy (B:=B) ν (hS.mono hA) ?_
  filter_upwards [hS,hB] with r hr hE
  exact hE.trans (shannon_le_subunit_renyi _ _ hq₁
    (fun _ hz=>occupied_positive ν hz) (occupied_probability_sum ν hr.1 hBound))

theorem subunit_dim_general_bounds (ν : Measure V) [IsProbabilityMeasure ν]
    {R order : ℝ} (hq : 0<order) (hq₁ : order<1) (hBound : ∀ᵐ x ∂ν,‖x‖≤R) :
    0≤renyiLowerDim ν R order ∧ renyiLowerDim ν R order≤renyiUpperDim ν R order ∧ renyiUpperDim ν R order≤finrank ℝ V :=
  subunit_dim_bounds_from_pair_ball ν hq hq₁ hBound zero_lt_one (s:=0)
    (fun ρ _=>by simpa only [Real.rpow_zero,one_mul] using
      (measureReal_le_one (μ:=differenceLaw ν) (s:=closedBall (0:V) ρ)))

theorem centered_ifs_subunit_deficit_upper [CompleteSpace V] [Nontrivial V] {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    {order : ℝ} (hq : 0<order) (hq₁ : order<1)
    {t : ℝ} (ht : 0<t) (htθ : peakHeight ν<t) (ht₁ : t<1) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,
      (finrank ℝ V:ℝ)-renyiLowerDim (convolutionPower ν (n+1)) (((n+1:ℕ):ℝ)*(Q:ℝ)) order≤C*t^(2*(n+1)) ∧
      (finrank ℝ V:ℝ)-renyiUpperDim (convolutionPower ν (n+1)) (((n+1:ℕ):ℝ)*(Q:ℝ)) order≤C*t^(2*(n+1)) := by
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  obtain ⟨hD,hL⟩ := support_spans_from_affine ν hSpan
  have hStrict := strict_from_scaled_similarity_system ν p A b r hA hp hν ha hβ hβ₁ hLo hHi Q.2 hSupp hSpan
  obtain ⟨C,hC,H⟩ := difference_max_ball_upper ν p A b r hA hp hν ha ha₁ hβ hβ₁ hLo hHi hQ
    (show 0≤2*(Q:ℝ) by positivity) hSupp' (differenceLaw_ae_norm_le ν hSupp') hCenter hL hD hStrict
    ht htθ ht₁
  refine ⟨C,hC,H.mono (fun n hn=>?_ )⟩
  letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
  obtain ⟨h₁,h₂,_⟩ := subunit_dim_bounds_from_pair_ball (convolutionPower ν (n+1)) hq hq₁
    (ae_convolutionPower_norm ν Q hSupp' (n+1)) hC (hn 0)
  constructor <;> linarith only [h₁,h₂]

#print axioms centered_ifs_subunit_deficit_upper
end PeakFlat.MeshSubunitDimensions
