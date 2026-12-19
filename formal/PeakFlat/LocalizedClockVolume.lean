import PeakFlat.PeaksFromLocalizedClock
import PeakFlat.NormalizedLowerSpectrum

/-! The genuine centered IFS volume theorem after the analytically
localized clock has been constructed. The packing and block estimates
are discharged in Lean, not assumed in this endpoint. -/
noncomputable section
namespace PeakFlat.LocalizedClockVolume
open MeasureTheory Measure Filter Topology Finset Set
open PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate PeakFlat.ActualLocalPhaseClock
  PeakFlat.TransitMarkovKernel PeakFlat.PeaksFromLocalizedClock PeakFlat.PositiveMarkovPowers
  PeakFlat.NormalizedLowerSpectrum PeakFlat.ActualSpectrumUpperRate
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace V]
variable {K : Type*} [Fintype K]

theorem volume_coefficient_from_localized_clock {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν] (p : Fin J→ℝ) (A : Fin J→V→L[ℝ] V)
    (b : Fin J→V) (r : Fin J→ℝ)
    (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (hSpan : affineSpan ℝ ν.support=⊤)
    (hθ : 0≤peakHeight ν) (hθ₁ : peakHeight ν<1)
    (d : Fin J→ℕ) (R : Fin J→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K)
    {c s : ℝ} (hc : 0<c) (hs : 1<s) (hRadius : ∀ n : ℕ,‖ω n k‖=c*s^n)
    {C q : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hHeight : Tendsto (fun n : ℕ=>fourier ν (ω n k)/u n k) atTop (𝓝 (peakHeight ν:ℂ)))
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (D : ℕ) (hD : 0<D) (hPos : ∀ i j,0<power (kernel d R p) D i j) :
    Tendsto (fun δ=>lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0)
        (𝓝 (PeakFlat.Rates.rate (peakHeight ν))) ∧
    Tendsto (fun δ=>upperSpectrumExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0)
        (𝓝 (PeakFlat.Rates.rate (peakHeight ν))) := by
  exact centered_ifs_actual_spectrum_coefficient_from_peaks ν (fun i=>ENNReal.ofReal (p i))
    A b r hA (fun _=>ENNReal.ofReal_ne_top) hν ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan hθ hθ₁
    (actual_peaks_from_localized_clock p A b ν hp hm hν d R hd ω hω hDecay u hu k hc hs hRadius
      hC hq hq₁ hHeight hLoc D hD hPos)

omit [Fintype K] in
theorem volume_coefficient_of_zero_peak {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν] (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V)
    (b : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,PeakFlat.ScaledSimilarityClosure.adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+b j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤)
    (hzero : peakHeight ν=0) :
    Tendsto (fun δ=>lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ=>upperSpectrumExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 0) := by
  have h := centered_ifs_actual_spectrum_coefficient_from_peaks ν p A b r hA hp hν ha ha₁ hβ hβ₁
    hLo hHi hQ hSupp hCenter hSpan (by simp [hzero]) (by simp [hzero]) (fun t ht hlt=>by
      rw [hzero] at hlt
      exact ((lt_asymm ht) hlt).elim)
  simpa only [hzero,PeakFlat.Rates.rate,PeakFlat.Rates.loss,Real.log_zero,neg_zero,inv_zero] using h

#print axioms volume_coefficient_from_localized_clock
#print axioms volume_coefficient_of_zero_peak
end PeakFlat.LocalizedClockVolume
