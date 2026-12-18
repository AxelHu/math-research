import PeakFlat.ConvolutionEntropy
import PeakFlat.EuclideanGrid
import Mathlib.Tactic

/-! The original lower Shannon-entropy deficit for actual occupied
half-open meshes of convolution powers, with a constant independent
of the convolution order in front of the exponential loss. -/
noncomputable section
namespace PeakFlat.ActualMeshRate
open MeasureTheory Measure Set Metric Real Filter Topology Finset
open LowPassSchwartz ActualFourierLaw ConvolutionEntropy EuclideanGrid EntropyBarrier
open scoped RealInnerProductSpace ENNReal MeasureTheory
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem ae_conv_norm (ν ν' : Measure V) [IsProbabilityMeasure ν'] (R S : ℝ)
    (hν : ∀ᵐ x ∂ν,‖x‖≤R) (hν' : ∀ᵐ x ∂ν',‖x‖≤S) :
    ∀ᵐ z ∂(ν ∗ ν'),‖z‖≤R+S := by
  change ∀ᵐ z ∂(Measure.map (fun p : V×V=>p.1+p.2) (ν.prod ν')),‖z‖≤R+S
  rw [ae_map_iff (by fun_prop) (isClosed_le continuous_norm continuous_const).measurableSet]
  apply (ae_prod_iff_ae_ae
    (show MeasurableSet {p : V×V | ‖p.1+p.2‖≤R+S} from
      (isClosed_le (by fun_prop) continuous_const).measurableSet)).mpr
  filter_upwards [hν] with x hx
  filter_upwards [hν'] with y hy
  exact (norm_add_le x y).trans (add_le_add hx hy)

theorem ae_convolutionPower_norm (ν : Measure V) [IsProbabilityMeasure ν] (R : ℝ)
    (hν : ∀ᵐ x ∂ν,‖x‖≤R) (m : ℕ) :
    ∀ᵐ z ∂convolutionPower ν m,‖z‖≤(m:ℝ)*R := by
  induction m with
  | zero =>
    change ∀ᵐ z ∂Measure.dirac (0:V),‖z‖≤(↑(0:ℕ):ℝ)*R
    exact ae_dirac_eq (0:V) ▸ by simp
  | succ m ih =>
    change ∀ᵐ z ∂(convolutionPower ν m ∗ ν),‖z‖≤(↑(m+1):ℝ)*R
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ae_conv_norm _ _ _ _ ih hν

def meshEntropy (ν : Measure V) (R r : ℝ) : ℝ :=
  entropy (occupied ν R r) (fun z=>ν.real (mesh r z))

theorem convolution_mesh_shannon {J : Type*}
    (B : Finset J) (p : J→ℝ) (A : J→(V→L[ℝ] V)) (v : J→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i∈B,0≤p i)
    (hm : ∑ i∈B,p i=1)
    (hνEq : ν=∑ i∈B,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+v i))
    {R a b θ : ℝ} (hR : 0≤R) (hSupport : ∀ᵐ x ∂ν,‖x‖≤R)
    (ha : 0<a) (hb : 0≤b) (hb' : b<1)
    (hLower : ∀ i∈B,∀ ξ,a*‖ξ‖≤‖(A i).adjoint ξ‖)
    (hUpper : ∀ i∈B,∀ ξ,‖(A i).adjoint ξ‖≤b*‖ξ‖)
    (hθ : 0<θ) (hθ' : θ≤1)
    (hPeak : ∀ R ε,0<ε → ∃ ξ : V,R≤‖ξ‖ ∧ θ-ε<‖fourier ν ξ‖) :
    ∃ κ>0,∀ m : ℕ,∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      meshEntropy (convolutionPower ν m) ((m:ℝ)*R) r ≤
        ((Module.finrank ℝ V:ℝ)-κ*θ^(2*m))*log r⁻¹+C := by
  obtain ⟨ξ,hFirst,hξPeaks,hξ⟩ :=
    lacunary_peaks_of_similarity_measure B p A v ν hp hm hνEq ha hb hb' hLower hUpper hPeak
  let Q := 4/a
  have hξ0 : 0<‖ξ 0‖ := (by norm_num : (0:ℝ)<4).trans_le hFirst
  have hQ : (1:ℝ)<Q := by
    have L := (hξ 0).1.trans (hξ 0).2
    have H := le_of_mul_le_mul_right L hξ0
    exact (by norm_num : (1:ℝ)<4).trans_le H
  let D := distConstant V
  have hD : 0<D := distConstant_pos _
  refine ⟨(16*log Q)⁻¹,inv_pos.mpr (mul_pos (by norm_num) (log_pos hQ)),?_⟩
  intro m
  let νm := convolutionPower ν m
  let Rm := (m:ℝ)*R
  have hRm : 0≤Rm := mul_nonneg (Nat.cast_nonneg _) hR
  letI : IsProbabilityMeasure νm := convolutionPower_probability ν m
  have hSupp := ae_convolutionPower_norm ν R hSupport m
  obtain ⟨C,hC⟩ := convolution_shannon_deficit_from_peaks (I:=Addr V) ν m
    (Rm+2*D) (by positivity) 1 D one_pos hD ξ (fun j=>(hξ j).1) hFirst
    hQ (fun j=>(hξ j).2) hθ hθ' hξPeaks
  let r₀ := θ^m/(8*π*D*‖ξ 0‖)
  have hr₀ : 0<r₀ := div_pos (pow_pos hθ _) (by positivity)
  have hTiny : ∀ᶠ r : ℝ in 𝓝[>] 0,r<min 1 r₀ :=
    (gt_mem_nhds (lt_min one_pos hr₀)).filter_mono nhdsWithin_le_nhds
  refine ⟨C,?_⟩
  filter_upwards [hTiny, (show ∀ᶠ r : ℝ in 𝓝[>] 0,r∈Set.Ioi (0:ℝ) from self_mem_nhdsWithin)]
    with r hsmall hr
  have hr' : 0<r := hr
  have hr₁ : r≤1 := hsmall.le.trans (min_le_left _ _)
  have hr₂ : r≤r₀ := hsmall.le.trans (min_le_right _ _)
  have hcut : ‖ξ 0‖≤θ^m/(8*π*D*r) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H := (le_div_iff₀ (show 0<8*π*D*‖ξ 0‖ by positivity)).mp hr₂
    convert H using 1
    ring
  let cells := occupied νm Rm r
  have H := hC cells (mesh r) (corner r) hr' hcut
    (fun _ hz=>occupied_positive νm hz) (fun z _=>mesh_measurable r z)
    (fun _ _ _ _ hne=>mesh_disjoint hr' (mem_univ _) (mem_univ _) hne)
    (occupied_cover νm hr' hSupp)
    (fun _ hz=>occupied_cell_local νm hr' hr₁ hSupp hz)
    (fun z _=>by rw [mesh_volume hr',one_mul])
    (fun z _ x hx=>mesh_distance hr' z x hx)
  change entropy cells (fun z=>νm.real (mesh r z))≤_
  simpa only [div_eq_mul_inv,mul_comm (θ^(2*m))] using H

#print axioms ae_convolutionPower_norm
#print axioms convolution_mesh_shannon
def infinity (V : Type*) [NormedAddCommGroup V] : Filter V :=
  Filter.comap (fun x : V=>‖x‖) atTop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
instance infinity_neBot [Nontrivial V] : NeBot (infinity V) := by
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp ht
  obtain ⟨u,hu⟩ := exists_ne (0:V)
  have hu' : 0<‖u‖ := norm_pos_iff.mpr hu
  let q := max M 0 / ‖u‖
  have hq : 0≤q := div_nonneg (le_max_right _ _) (norm_nonneg _)
  have he : ‖q • u‖=max M 0 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq,div_mul_cancel₀ _ hu'.ne']
  exact ⟨q • u,hM _ (he.symm ▸ le_max_left M 0)⟩

def peakHeight (ν : Measure V) : ℝ := limsup (fun ξ=>‖fourier ν ξ‖) (infinity V)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem peakHeight_upper [Nontrivial V] (ν : Measure V) [IsProbabilityMeasure ν] :
    peakHeight ν≤1 :=
  limsup_le_of_le (isCoboundedUnder_le_of_le _ fun _=>norm_nonneg _) (Eventually.of_forall (fourier_norm_le_one ν))

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem near_peakHeight [Nontrivial V] (ν : Measure V) (R ε : ℝ) (hε : 0<ε) :
    ∃ ξ : V,R≤‖ξ‖ ∧ peakHeight ν-ε<‖fourier ν ξ‖ := by
  have hP : ∃ᶠ ξ in infinity V,peakHeight ν-ε<‖fourier ν ξ‖ :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le _ fun x=>norm_nonneg _)
      (sub_lt_self _ hε)
  have hR : ∀ᶠ ξ : V in infinity V,R≤‖ξ‖ :=
    eventually_comap.mpr ((eventually_ge_atTop R).mono fun _ hx _ he=>he ▸ hx)
  exact (hP.and_eventually hR).exists.imp (fun _ h=>h.symm)

theorem convolution_mesh_shannon_limsup [Nontrivial V] {J : Type*}
    (B : Finset J) (p : J→ℝ) (A : J→(V→L[ℝ] V)) (v : J→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i∈B,0≤p i)
    (hm : ∑ i∈B,p i=1)
    (hνEq : ν=∑ i∈B,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+v i))
    {R a b : ℝ} (hR : 0≤R) (hSupport : ∀ᵐ x ∂ν,‖x‖≤R)
    (ha : 0<a) (hb : 0≤b) (hb' : b<1)
    (hLower : ∀ i∈B,∀ ξ,a*‖ξ‖≤‖(A i).adjoint ξ‖)
    (hUpper : ∀ i∈B,∀ ξ,‖(A i).adjoint ξ‖≤b*‖ξ‖)
    (hθ : 0<peakHeight ν) :
    ∃ κ>0,∀ m : ℕ,∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      meshEntropy (convolutionPower ν m) ((m:ℝ)*R) r ≤
        ((Module.finrank ℝ V:ℝ)-κ*(peakHeight ν)^(2*m))*log r⁻¹+C :=
  convolution_mesh_shannon B p A v ν hp hm hνEq hR hSupport ha hb hb' hLower hUpper
    hθ (peakHeight_upper ν) (near_peakHeight ν)

#print axioms infinity_neBot
#print axioms near_peakHeight
#print axioms convolution_mesh_shannon_limsup


omit [BorelSpace V] in
theorem meshEntropy_nonneg (ν : Measure V) [IsProbabilityMeasure ν] (R r : ℝ) :
    0≤meshEntropy ν R r := by
  unfold meshEntropy entropy
  apply neg_nonneg.mpr
  exact Finset.sum_nonpos fun i _=>mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
    (log_nonpos measureReal_nonneg measureReal_le_one)

def shannonUpperDim (ν : Measure V) (R : ℝ) : ℝ :=
  limsup (fun r : ℝ=>meshEntropy ν R r / log r⁻¹) (𝓝[>] 0)

omit [BorelSpace V] in
theorem shannonUpperDim_le (ν : Measure V) [IsProbabilityMeasure ν] (R s C : ℝ)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0,meshEntropy ν R r≤s*log r⁻¹+C) :
    shannonUpperDim ν R≤s := by
  have hLog : Tendsto (fun r : ℝ=>log r⁻¹) (𝓝[>] 0) atTop := by
    simpa only [log_inv] using tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hLogPos : ∀ᶠ r : ℝ in 𝓝[>] 0,0<log r⁻¹ := hLog.eventually (eventually_gt_atTop 0)
  have hZero : Tendsto (fun r : ℝ=>C/log r⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hLog).const_mul C
  apply le_of_forall_pos_le_add
  intro ε hε
  have hB : ∀ᶠ r : ℝ in 𝓝[>] 0,0≤meshEntropy ν R r/log r⁻¹ :=
    hLogPos.mono fun _ hr=>div_nonneg (meshEntropy_nonneg ν R _) hr.le
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hB)
  filter_upwards [h,hLogPos,hZero.eventually_lt_const hε] with r H hL hE
  have hR := div_le_div_of_nonneg_right H hL.le
  rw [add_div,mul_div_cancel_right₀ _ hL.ne'] at hR
  linarith only [hR,hE]

theorem convolution_shannon_dimension_deficit [Nontrivial V] {J : Type*}
    (B : Finset J) (p : J→ℝ) (A : J→(V→L[ℝ] V)) (v : J→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i∈B,0≤p i)
    (hm : ∑ i∈B,p i=1)
    (hνEq : ν=∑ i∈B,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+v i))
    {R a b : ℝ} (hR : 0≤R) (hSupport : ∀ᵐ x ∂ν,‖x‖≤R)
    (ha : 0<a) (hb : 0≤b) (hb' : b<1)
    (hLower : ∀ i∈B,∀ ξ,a*‖ξ‖≤‖(A i).adjoint ξ‖)
    (hUpper : ∀ i∈B,∀ ξ,‖(A i).adjoint ξ‖≤b*‖ξ‖)
    (hθ : 0<peakHeight ν) :
    ∃ κ>0,∀ m : ℕ,κ*(peakHeight ν)^(2*m)≤
      (Module.finrank ℝ V:ℝ)-shannonUpperDim (convolutionPower ν m) ((m:ℝ)*R) := by
  obtain ⟨κ,hκ,h⟩ := convolution_mesh_shannon_limsup B p A v ν hp hm hνEq hR hSupport
    ha hb hb' hLower hUpper hθ
  refine ⟨κ,hκ,fun m=>?_⟩
  obtain ⟨C,hC⟩ := h m
  letI : IsProbabilityMeasure (convolutionPower ν m) := convolutionPower_probability ν m
  have H := shannonUpperDim_le _ _ _ C hC
  linarith only [H]

#print axioms shannonUpperDim_le
#print axioms convolution_shannon_dimension_deficit

end PeakFlat.ActualMeshRate
