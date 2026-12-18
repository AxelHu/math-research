import PeakFlat.LocalizedDiscreteTraces
import PeakFlat.LocalizedClockCover
import PeakFlat.FourierStrict

/-! The paper's two spectrum coefficients, for the actual centered
similarity measure after a represented discrete reduction and completed
trace production for the genuine anchored phase lags. -/
noncomputable section
namespace PeakFlat.DiscreteTraceSpectrum
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw PeakFlat.DiscreteClockWords
  PeakFlat.ClockFrequencyOrbit PeakFlat.LocalizedDiscreteTraces PeakFlat.LocalizedClockVolume
  PeakFlat.DiscreteClockTraceInput PeakFlat.FourierGaugeTranslation
  PeakFlat.LocalizedClockCover PeakFlat.NormalizedLowerSpectrum PeakFlat.CoverExponent
  PeakFlat.ActualSpectrumUpperRate PeakFlat.FourierStrict
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace V]

theorem volume_and_cover_from_discrete_traces {J : ℕ}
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
    let c := PeakFlat.Rates.rate (peakHeight ν)
    Tendsto (fun δ=>lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
    Tendsto (fun δ=>upperSpectrumExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
    Tendsto (fun δ=>lowerCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
    Tendsto (fun δ=>upperCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) := by
  have hθ₁ := peakHeight_lt_one_of_affine_spanning univ p (fun j=>rep (g j)) b ν
    (fun i _=>(hp i).le) hm hν hSpan Q.2 hSupp ha hβ hβ₁
    (fun i _ ξ=>by rw [hRatio i ξ]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg ξ))
    (fun i _ ξ=>by rw [hRatio i ξ]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg ξ))
  obtain ⟨v,u,E,q,D,hv,hE,hq,hq₁,hD,hPos,hu,hω,hRad,hDecay,hHeight,hPhase⟩ :=
    localized_clock_of_discrete_traces ν hθ rep A hr hr₁ hAR clk hOne hMul hA
      hK g d hg hd hGen p hp hm b hν i₀ (⟨β,hβ⟩:ℝ≥0) (by exact_mod_cast hβ₁)
      (fun ξ=>by rw [hRatio i₀ ξ]; exact mul_le_mul_of_nonneg_right (hHi i₀) (norm_nonneg ξ)) hTrace
  let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
  let k₀ : K clk := ⟨1,hOne⟩
  obtain ⟨h₁,h₂⟩ := volume_coefficient_from_localized_clock ν p (fun j=>rep (g j)) b ratios
    (fun i=>(hp i).le) hm hν hRatio ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le hθ₁
    d R hd (omega rep A v clk) hω hDecay u hu k₀ (hr.trans_le hv) ((one_lt_inv₀ hr).mpr hr₁)
    (fun n=>hRad n k₀) hE.le hq hq₁ (hHeight k₀) hPhase D hD hPos
  obtain ⟨h₃,h₄⟩ := unit_cover_coefficient_from_localized_clock ν p (fun j=>rep (g j)) b ratios
    (fun i=>(hp i).le) hm hν hRatio ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ.le hθ₁
    d R hd (omega rep A v clk) hω hDecay u hu k₀ (hr.trans_le hv) ((one_lt_inv₀ hr).mpr hr₁)
    (fun n=>hRad n k₀) hE.le hq hq₁ (hHeight k₀) hPhase D hD hPos
  exact ⟨h₁,h₂,h₃,h₄⟩

#print axioms volume_and_cover_from_discrete_traces
end PeakFlat.DiscreteTraceSpectrum
