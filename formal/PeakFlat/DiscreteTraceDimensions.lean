import PeakFlat.QuantitativeDiscreteTraceClock
import PeakFlat.PositiveClockDimensionRoots
import PeakFlat.PositiveClockMeasureRoots
import PeakFlat.FiniteStationaryProbability

/-! The actual dimension endpoint conclusions after the same represented
discrete reduction and completed arithmetic trace production used
by the spectrum result. -/
noncomputable section
namespace PeakFlat.DiscreteTraceDimensions
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw PeakFlat.DiscreteClockWords
  PeakFlat.ClockFrequencyOrbit PeakFlat.QuantitativeDiscreteTraceClock
  PeakFlat.DiscreteClockTraceInput PeakFlat.FourierGaugeTranslation PeakFlat.FourierStrict
  PeakFlat.ConvolutionEntropy PeakFlat.DeficitRootUpper PeakFlat.InfinityDeficitRoot
  PeakFlat.SubunitRenyiDeficits PeakFlat.RenyiDeficitExact PeakFlat.HausdorffRate
  PeakFlat.PositiveClockDimensionRoots PeakFlat.PositiveClockMeasureRoots
  PeakFlat.TransitMarkovKernel PeakFlat.FiniteStationaryProbability
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace V]

theorem dimension_roots_from_discrete_traces {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0<peakHeight ν)
    (rep : G→* (V→L[ℝ] V)) (A : G) {r : ℝ} (hr : 0<r) (hr₁ : r<1)
    (hAR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (clk : G→ℤ) (hOne : clk 1=0)
    (hMul : ∀ x y,clk (x*y)=clk x+clk y) (hA : clk A=1) [Fintype (K clk)]
    (hK : ∀ k : K clk,∀ x,‖(rep k.val).adjoint x‖=‖x‖)
    (g : Fin J→G) (d : Fin J→ℕ) (hg : ∀ i,clk (g i)=d i) (hd : ∀ i,0<d i)
    (hGen : ∀ a,∃ w,wordGroup g w=a)
    (p : Fin J→ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1) (b : Fin J→V)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>rep (g i) x+b i))
    (ratios : Fin J→ℝ)
    (hRatio : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (rep (g j)) (ratios j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤ratios j) (hHi : ∀ j,ratios j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    (i₀ : Fin J)
    (hTrace : ∀ c : V,rep (g i₀) c+b i₀=c → ∀ v : V,r≤‖v‖ →
      (∀ k : K clk,Tendsto (fun n : ℕ=>‖fourier ν (omega rep A v clk n k)‖)
        atTop (𝓝 (peakHeight ν))) →
      tracesOfSquareSummableIntegerLags (omega rep A v clk)
        (shiftOffsets (fun i=>rep (g i)) b (-c))) :
    (Tendsto (rootDeficit (upperDimDef ν)) atTop (𝓝 (peakHeight ν)) ∧
      Tendsto (rootDeficit (lowerDimDef ν)) atTop (𝓝 (peakHeight ν))) ∧
    (∀ {order : ℝ},0<order → order<1 →
      Tendsto (rootDeficit (highRenyiDef ν Q order)) atTop (𝓝 ((peakHeight ν)^2)) ∧
      Tendsto (rootDeficit (lowRenyiDef ν Q order)) atTop (𝓝 ((peakHeight ν)^2))) ∧
    (Tendsto (rootDeficit (lowHausdorffDef ν)) atTop (𝓝 ((peakHeight ν)^2)) ∧
      Tendsto (rootDeficit (highHausdorffDef ν)) atTop (𝓝 ((peakHeight ν)^2)) ∧
      Tendsto (rootDeficit (lowerPackDef ν)) atTop (𝓝 ((peakHeight ν)^2)) ∧
      Tendsto (rootDeficit (upperPackDef ν)) atTop (𝓝 ((peakHeight ν)^2))) := by
  have hθ₁ := peakHeight_lt_one_of_affine_spanning univ p (fun j=>rep (g j)) b ν
    (fun i _=>(hp i).le) hm hν hSpan Q.2 hSupp ha hβ hβ₁
    (fun i _ ξ=>by rw [hRatio i ξ]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg ξ))
    (fun i _ ξ=>by rw [hRatio i ξ]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg ξ))
  obtain ⟨v,u,E,q,M,σ,D,hv,hE,hq,hq₁,hM,hσ,hσ₁,hD,hPos,hu,hω,hRad,hDecay,hHeight,hPhase⟩ :=
    quantitative_clock_of_discrete_traces ν hθ rep A hr hr₁ hAR clk hOne hMul hA
      hK g d hg hd hGen p hp hm b hν i₀ (⟨β,hβ⟩:ℝ≥0) (by exact_mod_cast hβ₁)
      (fun ξ=>by rw [hRatio i₀ ξ]; exact mul_le_mul_of_nonneg_right (hHi i₀) (norm_nonneg ξ)) hTrace
  let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
  let k₀ : K clk := ⟨1,hOne⟩
  haveI : Nonempty (K clk) := ⟨k₀⟩
  let P := kernel d R p
  obtain ⟨π,hπ,hπ₁,hπP⟩ := finite_stationary_probability P
    (kernel_nonneg d R p (fun i=>(hp i).le)) (kernel_row_mass d R p hm)
  have hνE : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>rep (g i) x+b i) := hν
  have hSupp' : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ) :=
    (show ∀ᵐ x ∂ν,x∈ν.support from ν.support_mem_ae).mono hSupp
  have hI := centered_ifs_infty_root_upper ν (fun i=>ENNReal.ofReal (p i)) (fun j=>rep (g j)) b ratios
    hRatio (fun _=>ENNReal.ofReal_ne_top) hνE ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le
  have hH := centered_ifs_hausdorff_root_bounds ν (fun i=>ENNReal.ofReal (p i)) (fun j=>rep (g j)) b ratios
    hRatio (fun _=>ENNReal.ofReal_ne_top) hνE ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le
  have hG := (one_lt_inv₀ hr).mpr hr₁
  have hS : 0<‖v‖ := hr.trans_le hv
  constructor
  · exact clock_infinity_exact_root p (fun j=>rep (g j)) b ν (fun i=>(hp i).le) hm hν d R hd
      (omega rep A v clk) hω hDecay u hu k₀ (peakHeight ν) hθ hθ₁.le hE.le hq hq₁ hM hσ.le hσ₁
      hPhase D hD hPos (fun n=>hHeight n k₀) π hπ hπ₁ hπP hG hS (fun n=>hRad n k₀) hSupp'
      ⟨hI.2,hI.1⟩
  · constructor
    · intro order ho ho₁
      have hR := centered_ifs_subunit_root_bounds ν (fun i=>ENNReal.ofReal (p i)) (fun j=>rep (g j)) b ratios
        hRatio (fun _=>ENNReal.ofReal_ne_top) hνE ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le order ho ho₁
      exact clock_subunit_exact_root p (fun j=>rep (g j)) b ν (fun i=>(hp i).le) hm hν d R hd
        (omega rep A v clk) hω hDecay u hu k₀ (peakHeight ν) hθ hθ₁.le hE.le hq hq₁ hM hσ.le hσ₁
        hPhase D hD hPos (fun n=>hHeight n k₀) π hπ hπ₁ hπP hG hS (fun n=>hRad n k₀) hSupp' ho ho₁
        ⟨hR.2.1,hR.1⟩
    · exact clock_measure_dimension_exact_roots p (fun j=>rep (g j)) b ν (fun i=>(hp i).le) hm hν d R hd
        (omega rep A v clk) hω hDecay u hu k₀ (peakHeight ν) hθ hθ₁.le hE.le hq hq₁ hM hσ.le hσ₁
        hPhase D hD hPos (fun n=>hHeight n k₀) π hπ hπ₁ hπP hG hS (fun n=>hRad n k₀) hSupp' hH.1

#print axioms dimension_roots_from_discrete_traces
end PeakFlat.DiscreteTraceDimensions
