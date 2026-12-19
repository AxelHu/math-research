import PeakFlat.Bridge.FourierModel
import PeakFlat.Bridge.OrbitAction
import PeakFlat.Bridge.RealizedClock

/-! A finite-state clock with exponentially localized phases is forced
by a positive Fourier peak of any spanning similarity law. No arithmetic
classification, discrete image or transversality data are assumed. -/

noncomputable section
namespace PeakBridge
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate PeakFlat.PeakProjectionMeasure
  PeakFlat.PeakProjectionSystem PeakFlat.PeakProjectionClock PeakFlat.ScaledSimilarityClosure
open scoped ENNReal NNReal
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem PeakSystem.orbit_reduction (T : PeakSystem I V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hF : T.F=fourier ν) (hθ : T.θ=peakHeight ν) :
    ∃ (u : V) (B : ℝ), ‖u‖=1 ∧ 0<B ∧ T.Separated u B ∧
      Nontrivial (T.orbitSpan u) ∧
      peakHeight (ν.map (T.orbitSpan u).orthogonalProjection)=peakHeight ν := by
  obtain ⟨x,hx,hpeak⟩ := exists_extremizing_fourier_sequence ν
  obtain ⟨u,f,hu,hf,hlim⟩ := normalized_subsequence x hx
  have hX : T.Extremal (x ∘ f) := by
    unfold PeakSystem.Extremal
    rw [hF,hθ]
    exact ⟨hx.comp hf.tendsto_atTop,hpeak.comp hf.tendsto_atTop⟩
  obtain ⟨B,hB,hsep⟩ := T.separated_direction hX hlim
  refine ⟨u,B,hu,hB,hsep,?_⟩
  apply peakHeight_orthogonal_reduction _ ν univ T.p (fun i _ => (T.p_pos i).le) T.mass
    T.L T.c (fun i _ => T.char_unit i) _ T.r T.a_pos T.β_pos.le T.β_lt
    (fun i _ => ⟨T.lower i,T.upper i⟩) (fun i _ => T.ratio i) (fun i _ => T.frequency_commutes u i)
    (x ∘ f) hX.1 (hpeak.comp hf.tendsto_atTop) (transverse_error _ (T.center_mem u) hlim)
  intro z
  rw [← hF]
  simpa only [mul_assoc] using (T.eqn z).symm

theorem actual_clock {J : ℕ} (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0 < peakHeight ν)
    (A : Fin J → V →L[ℝ] V) (b : Fin J → V) (p : Fin J → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => A i x+b i))
    (r : Fin J → ℝ) (hR : ∀ i, adjointRatio (A i) (r i))
    {a β : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ i, a≤r i) (hHi : ∀ i, r i≤β)
    (Q : ℝ≥0) (hSupp : ∀ x∈ν.support, ‖x‖≤(Q:ℝ)) (hSpan : affineSpan ℝ ν.support=⊤) :
    HasClock ν A b p := by
  obtain ⟨T,hF,hheight,hL⟩ := fourier_model ν hθ A b p hp hm hν r hR ha hβ hβ₁ hLo hHi Q hSupp hSpan
  obtain ⟨u,B,_,hB,hsep,hnt,hPeak⟩ := T.orbit_reduction ν hF hheight
  let W := T.orbitSpan u
  letI : Nontrivial W := hnt
  have hcomm := T.primal_commutes u A hL
  have hr (i) := ha.trans_le (hLo i)
  have hratio (i) : adjointRatio (restrictLinear W (A i)) (r i) := by
    intro x
    rw [Submodule.coe_norm,restrict_adjoint_coe W (A i) (hcomm i),hR i]
    rfl
  obtain ⟨G,g,S,hgen,hinj,hrep,hscale,hR'⟩ :=
    similarity_group (fun i => restrictLinear W (A i)) r hr hratio
  have hFreq (i) (x : W) : ((S.rep (g i)).adjoint x : V) = T.L i x := by
    rw [hrep,restrict_adjoint_coe W _ (hcomm i),hL]
  have hall := T.all_maps_separated W S rfl hB hsep hinj hR' g hgen hFreq
  obtain ⟨i₀⟩ := T.nonempty
  apply clock_from_separated_group W ν hθ hPeak A b p hp hm hν hcomm S hR' hB hall g hgen
    hrep _ i₀ ⟨β,hβ⟩ hβ₁
  · intro ξ
    rw [hR i₀]
    exact mul_le_mul_of_nonneg_right (hHi i₀) (norm_nonneg _)
  · intro i
    rw [hscale]
    exact (hHi i).trans_lt hβ₁

end PeakBridge
