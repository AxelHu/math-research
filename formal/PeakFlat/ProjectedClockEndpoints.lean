import PeakFlat.ProjectedDiscreteTraceClock
import PeakFlat.DiscreteTraceDimensions
import PeakFlat.DiscreteTraceSpectrum

/-! Endpoints obtained from any lifted clock. These conclusions concern the
unprojected law and its actual convolution powers in the ambient dimension. -/
noncomputable section
namespace PeakFlat.ProjectedClockEndpoints
open MeasureTheory Filter Topology Finset ActualMeshRate ActualFourierLaw
open PeakFlat.ProjectedDiscreteTraceClock PeakFlat.PositiveMarkovPowers
  PeakFlat.FourierStrict PeakFlat.FiniteStationaryProbability PeakFlat.TransitMarkovKernel
  PeakFlat.InfinityDeficitRoot PeakFlat.RenyiDeficitExact PeakFlat.SubunitRenyiDeficits PeakFlat.HausdorffRate
  PeakFlat.PositiveClockDimensionRoots PeakFlat.PositiveClockMeasureRoots
  PeakFlat.DeficitRootUpper PeakFlat.LocalizedClockVolume PeakFlat.LocalizedClockCover
  PeakFlat.NormalizedLowerSpectrum PeakFlat.CoverExponent PeakFlat.ActualSpectrumUpperRate
open scoped NNReal ENNReal Pointwise
variable {V K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [Fintype K]

theorem all_projected_clock_dimension_roots {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0<peakHeight ν)
    (A : Fin J → V →L[ℝ] V) (b : Fin J → V)
    (p : Fin J → ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : Fin J → ℕ) (hd : ∀ i,0<d i) (R : Fin J → Equiv.Perm K) (k₀ : K)
    {r : ℝ} (hr : 0<r) (hr₁ : r<1) (C : Clock ν A b p d R r)
    (ratios : Fin J → ℝ)
    (hRatio : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (ratios j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤ratios j) (hHi : ∀ j,ratios j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤) :
    (Tendsto (rootDeficit (upperDimDef ν)) atTop (𝓝 (peakHeight ν)) ∧
      Tendsto (rootDeficit (lowerDimDef ν)) atTop (𝓝 (peakHeight ν))) ∧
    (∀ {order : ℝ},0<order → order<1 →
      Tendsto (rootDeficit (highRenyiDef ν Q order)) atTop (𝓝 ((peakHeight ν)^2)) ∧
      Tendsto (rootDeficit (lowRenyiDef ν Q order)) atTop (𝓝 ((peakHeight ν)^2))) ∧
    (Tendsto (rootDeficit (lowHausdorffDef ν)) atTop (𝓝 ((peakHeight ν)^2)) ∧
      Tendsto (rootDeficit (highHausdorffDef ν)) atTop (𝓝 ((peakHeight ν)^2)) ∧
      Tendsto (rootDeficit (lowerPackDef ν)) atTop (𝓝 ((peakHeight ν)^2)) ∧
      Tendsto (rootDeficit (upperPackDef ν)) atTop (𝓝 ((peakHeight ν)^2))) := by
  have hθ₁ := peakHeight_lt_one_of_affine_spanning univ p A b ν
    (fun i _=>(hp i).le) hm hν hSpan Q.2 hSupp ha hβ hβ₁
    (fun i _ ξ=>by rw [hRatio i ξ]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg ξ))
    (fun i _ ξ=>by rw [hRatio i ξ]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg ξ))
  haveI : Nonempty K := ⟨k₀⟩
  obtain ⟨π,hπ,hπ₁,hπP⟩ := finite_stationary_probability (kernel d R p)
    (kernel_nonneg d R p (fun i=>(hp i).le)) (kernel_row_mass d R p hm)
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  have hI := centered_ifs_infty_root_upper ν (fun i=>ENNReal.ofReal (p i)) A b ratios
    hRatio (fun _=>ENNReal.ofReal_ne_top) hν ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le
  have hH := centered_ifs_hausdorff_root_bounds ν (fun i=>ENNReal.ofReal (p i)) A b ratios
    hRatio (fun _=>ENNReal.ofReal_ne_top) hν ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le
  have hG := (one_lt_inv₀ hr).mpr hr₁
  have hS := hr.trans_le C.base_ge
  constructor
  · exact clock_infinity_exact_root p A b ν (fun i=>(hp i).le) hm hν d R hd
      C.ω C.orbit C.decay C.u C.gauge_unit k₀ (peakHeight ν) hθ hθ₁.le C.E_pos.le C.q_pos C.q_lt_one
      C.M_nonneg C.σ_pos.le C.σ_lt_one C.phase C.D C.D_pos C.transition_positive (fun n=>C.height n k₀)
      π hπ hπ₁ hπP hG hS (fun n=>C.radius n k₀) hSupp' ⟨hI.2,hI.1⟩
  · constructor
    · intro order ho ho₁
      have hR := centered_ifs_subunit_root_bounds ν (fun i=>ENNReal.ofReal (p i)) A b ratios
        hRatio (fun _=>ENNReal.ofReal_ne_top) hν ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le order ho ho₁
      exact clock_subunit_exact_root p A b ν (fun i=>(hp i).le) hm hν d R hd
        C.ω C.orbit C.decay C.u C.gauge_unit k₀ (peakHeight ν) hθ hθ₁.le C.E_pos.le C.q_pos C.q_lt_one
        C.M_nonneg C.σ_pos.le C.σ_lt_one C.phase C.D C.D_pos C.transition_positive (fun n=>C.height n k₀)
        π hπ hπ₁ hπP hG hS (fun n=>C.radius n k₀) hSupp' ho ho₁ ⟨hR.2.1,hR.1⟩
    · exact clock_measure_dimension_exact_roots p A b ν (fun i=>(hp i).le) hm hν d R hd
        C.ω C.orbit C.decay C.u C.gauge_unit k₀ (peakHeight ν) hθ hθ₁.le C.E_pos.le C.q_pos C.q_lt_one
        C.M_nonneg C.σ_pos.le C.σ_lt_one C.phase C.D C.D_pos C.transition_positive (fun n=>C.height n k₀)
        π hπ hπ₁ hπP hG hS (fun n=>C.radius n k₀) hSupp' hH.1

omit [BorelSpace V] [Nontrivial V] in
theorem clock_normalized_height_limit {I : Type*} [Fintype I]
    (ν : Measure V) (A : I → V →L[ℝ] V) (b : I → V) (p : I → ℝ)
    (d : I → ℕ) (R : I → Equiv.Perm K) {r : ℝ} (C : Clock ν A b p d R r) (k : K) :
    Tendsto (fun n : ℕ => fourier ν (C.ω n k)/C.u n k) atTop (𝓝 ((peakHeight ν):ℂ)) := by
  have hN : Tendsto (fun n : ℕ => n/C.D) atTop atTop := by
    refine tendsto_atTop.mpr fun N=>?_
    filter_upwards [eventually_ge_atTop (C.D*N)] with n hn
    exact (Nat.le_div_iff_mul_le C.D_pos).mpr (by simpa [mul_comm] using hn)
  have hPow := ((tendsto_pow_atTop_nhds_zero_of_lt_one C.σ_pos.le C.σ_lt_one).comp hN).const_mul C.M
  rw [mul_zero] at hPow
  have H : Tendsto (fun n : ℕ => fourier ν (C.ω n k)/C.u n k-((peakHeight ν):ℂ))
      atTop (𝓝 0) := squeeze_zero_norm (fun n=>C.height n k) hPow
  exact (tendsto_sub_nhds_zero_iff.mp H)

theorem all_projected_clock_spectrum_coefficients {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0<peakHeight ν)
    (A : Fin J → V →L[ℝ] V) (b : Fin J → V)
    (p : Fin J → ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : Fin J → ℕ) (hd : ∀ i,0<d i) (R : Fin J → Equiv.Perm K) (k₀ : K)
    {r : ℝ} (hr : 0<r) (hr₁ : r<1) (C : Clock ν A b p d R r)
    (ratios : Fin J → ℝ)
    (hRatio : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (ratios j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤ratios j) (hHi : ∀ j,ratios j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤) :
    let c := PeakFlat.Rates.rate (peakHeight ν)
    Tendsto (fun δ=>lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
    Tendsto (fun δ=>upperSpectrumExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
    Tendsto (fun δ=>lowerCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
    Tendsto (fun δ=>upperCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) := by
  have hθ₁ := peakHeight_lt_one_of_affine_spanning univ p A b ν
    (fun i _=>(hp i).le) hm hν hSpan Q.2 hSupp ha hβ hβ₁
    (fun i _ ξ=>by rw [hRatio i ξ]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg ξ))
    (fun i _ ξ=>by rw [hRatio i ξ]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg ξ))
  have hG := (one_lt_inv₀ hr).mpr hr₁
  have hS := hr.trans_le C.base_ge
  have hH := clock_normalized_height_limit ν A b p d R C k₀
  obtain ⟨h₁,h₂⟩ := volume_coefficient_from_localized_clock ν p A b ratios
    (fun i=>(hp i).le) hm hν hRatio ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le hθ₁
    d R hd C.ω C.orbit C.decay C.u C.gauge_unit k₀ hS hG (fun n=>C.radius n k₀)
    C.E_pos.le C.q_pos C.q_lt_one hH C.phase C.D C.D_pos C.transition_positive
  obtain ⟨h₃,h₄⟩ := unit_cover_coefficient_from_localized_clock ν p A b ratios
    (fun i=>(hp i).le) hm hν hRatio ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le hθ₁
    d R hd C.ω C.orbit C.decay C.u C.gauge_unit k₀ hS hG (fun n=>C.radius n k₀)
    C.E_pos.le C.q_pos C.q_lt_one hH C.phase C.D C.D_pos C.transition_positive
  exact ⟨h₁,h₂,h₃,h₄⟩

#print axioms all_projected_clock_spectrum_coefficients
#print axioms all_projected_clock_dimension_roots
#print axioms clock_normalized_height_limit
end PeakFlat.ProjectedClockEndpoints
