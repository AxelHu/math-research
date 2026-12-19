import PeakFlat.Bridge.ActualClock
import PeakFlat.ProjectedClockEndpoints
import PeakFlat.ShannonDeficitExact
import PeakFlat.RenyiDeficitExact

/-! Both theorems for the original probability law, initially with a
zero first moment. All roots are taken at m=n+1, including in the
definitions of each deficit. -/

noncomputable section
namespace PeakBridge
open MeasureTheory Filter Topology PeakFlat.ActualMeshRate PeakFlat.ScaledSimilarityClosure
  PeakFlat.ProjectedClockEndpoints PeakFlat.PeakProjectionSystem
  PeakFlat.InfinityDeficitRoot PeakFlat.RenyiDeficitExact PeakFlat.ShannonDeficitExact
  PeakFlat.SubunitRenyiDeficits PeakFlat.HausdorffRate PeakFlat.PositiveClockMeasureRoots
  PeakFlat.DeficitRootUpper PeakFlat.LocalizedClockVolume PeakFlat.LocalizedClockCover
  PeakFlat.NormalizedLowerSpectrum PeakFlat.CoverExponent PeakFlat.ActualSpectrumUpperRate
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def Roots (f g : ℕ → ℝ) (t : ℝ) : Prop :=
  Tendsto (rootDeficit f) atTop (𝓝 t) ∧ Tendsto (rootDeficit g) atTop (𝓝 t)

def SpectrumLimits (ν : Measure V) : Prop :=
  let c := PeakFlat.Rates.rate (peakHeight ν)
  Tendsto (fun δ=>lowerExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
  Tendsto (fun δ=>upperSpectrumExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
  Tendsto (fun δ=>lowerCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c) ∧
  Tendsto (fun δ=>upperCoverExponent ν δ/(δ*PeakFlat.Rates.loss δ)) (𝓝[>] 0) (𝓝 c)

structure PaperLimits (ν : Measure V) (Q : ℝ) : Prop where
  range : 0 ≤ peakHeight ν ∧ peakHeight ν < 1
  finite : ∀ q : ℝ, 0 < q → q ≠ 1 →
    Roots (lowRenyiDef ν Q q) (highRenyiDef ν Q q) ((peakHeight ν)^2)
  shannon : Roots (lowShannonDef ν Q) (highShannonDef ν Q) ((peakHeight ν)^2)
  maximum : Roots (lowerDimDef ν) (upperDimDef ν) (peakHeight ν)
  hausdorff : Roots (lowHausdorffDef ν) (highHausdorffDef ν) ((peakHeight ν)^2)
  packing : Roots (lowerPackDef ν) (upperPackDef ν) ((peakHeight ν)^2)
  spectrum : SpectrumLimits ν

theorem centered_endpoints {J : ℕ} (ν : Measure V) [IsProbabilityMeasure ν]
    (A : Fin J → V →L[ℝ] V) (b : Fin J → V) (p : Fin J → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => A i x+b i))
    (r : Fin J → ℝ) (hR : ∀ i, adjointRatio (A i) (r i))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ i, a≤r i) (hHi : ∀ i, r i≤β)
    {Q : ℝ≥0} (hQ : 0<Q) (hSupp : ∀ x∈ν.support, ‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V, (∫ x,inner ℝ v x ∂ν)=0) (hSpan : affineSpan ℝ ν.support=⊤) :
    PaperLimits ν Q := by
  let w := fun i => ENNReal.ofReal (p i)
  have hw : ∀ i, w i≠⊤ := fun _ => ENNReal.ofReal_ne_top
  have hθ : 0 ≤ peakHeight ν := by
    obtain ⟨x,_,h⟩ := exists_extremizing_fourier_sequence ν
    exact ge_of_tendsto h (Eventually.of_forall (fun _ => norm_nonneg _))
  have hθ₁ := PeakFlat.FourierStrict.peakHeight_lt_one_of_affine_spanning Finset.univ p A b ν
    (fun i _ => (hp i).le) hm hν hSpan Q.2 hSupp ha hβ hβ₁
    (fun i _ x => by rw [hR i x]; exact mul_le_mul_of_nonneg_right (hLo i) (norm_nonneg x))
    (fun i _ x => by rw [hR i x]; exact mul_le_mul_of_nonneg_right (hHi i) (norm_nonneg x))
  have hsh := centered_ifs_shannon_root_exact ν w A b r hR hw hν ha ha₁ hβ hβ₁ hLo hHi hQ
    hSupp hCenter hSpan hθ
  have hlarge := centered_ifs_renyi_root_exact ν w A b r hR hw hν ha ha₁ hβ hβ₁ hLo hHi hQ
    hSupp hCenter hSpan hθ
  have assemble (hsmall : ∀ q : ℝ, 0<q → q<1 →
      Roots (lowRenyiDef ν Q q) (highRenyiDef ν Q q) ((peakHeight ν)^2))
      (hmax : Roots (lowerDimDef ν) (upperDimDef ν) (peakHeight ν))
      (hh : Roots (lowHausdorffDef ν) (highHausdorffDef ν) ((peakHeight ν)^2))
      (hpack : Roots (lowerPackDef ν) (upperPackDef ν) ((peakHeight ν)^2))
      (hs : SpectrumLimits ν) : PaperLimits ν Q := by
    refine ⟨⟨hθ,hθ₁⟩,?_,hsh,hmax,hh,hpack,hs⟩
    intro q hq hq₁
    exact (lt_or_gt_of_ne hq₁).elim (hsmall q hq) (hlarge q)
  rcases hθ.eq_or_lt with hzero | hpos
  · have hz := hzero.symm
    have hmax := centered_ifs_infty_root_of_zero_peak ν w A b r hR hw hν ha ha₁ hβ hβ₁ hLo hHi
      hQ hSupp hCenter hSpan hz
    have hh := (centered_ifs_hausdorff_root_bounds ν w A b r hR hw hν ha ha₁ hβ hβ₁ hLo hHi
      hQ hSupp hCenter hSpan hθ).2.2 hz
    have hpack := zero_height_packing_from_hausdorff ν hh.1
    have hv := volume_coefficient_of_zero_peak ν w A b r hR hw hν ha ha₁ hβ hβ₁ hLo hHi
      hQ hSupp hCenter hSpan hz
    have hc := unit_cover_coefficient_of_zero_peak ν w A b r hR hw hν ha ha₁ hβ hβ₁ hLo hHi
      hQ hSupp hCenter hSpan hz
    refine assemble ?_ ?_ ?_ ?_ ?_
    · intro q hq hq₁
      rw [hz,show (0:ℝ)^2=0 by norm_num]
      exact (centered_ifs_subunit_root_bounds ν w A b r hR hw hν ha ha₁ hβ hβ₁ hLo hHi hQ
        hSupp hCenter hSpan hθ q hq hq₁).2.2 hz
    · rw [hz]; exact hmax
    · rw [hz,show (0:ℝ)^2=0 by norm_num]; exact hh
    · rw [hz,show (0:ℝ)^2=0 by norm_num]; exact hpack
    · unfold SpectrumLimits
      have hr : PeakFlat.Rates.rate (peakHeight ν)=0 := by
        simp [hz,PeakFlat.Rates.rate,PeakFlat.Rates.loss]
      rw [hr]
      exact ⟨hv.1,hv.2,hc⟩
  · obtain ⟨K,fin,k,d,R,s,hd,hs,hs₁,⟨C⟩⟩ :=
      actual_clock ν hpos A b p hp hm hν r hR ha hβ hβ₁ hLo hHi Q hSupp hSpan
    obtain ⟨hmax,hsmall,hh₁,hh₂,hp₁,hp₂⟩ :=
      all_projected_clock_dimension_roots ν hpos A b p hp hm hν d hd R k hs hs₁ C r hR ha ha₁ hβ
        hβ₁ hLo hHi hQ hSupp hCenter hSpan
    have hspec := all_projected_clock_spectrum_coefficients ν hpos A b p hp hm hν d hd R k hs hs₁ C
      r hR ha ha₁ hβ hβ₁ hLo hHi hQ hSupp hCenter hSpan
    exact assemble (fun _ hq hq₁ => (hsmall hq hq₁).symm) hmax.symm ⟨hh₁,hh₂⟩ ⟨hp₁,hp₂⟩ hspec

end PeakBridge
