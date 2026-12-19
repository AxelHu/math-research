import PeakCoeff.Link.AmbientPeaks
import PeakCoeff.Link.UniformShift
import PeakFlat.Bridge.Support

/-! Specialization to the anchored self-similar probability of the
paper. A positive peak is the only extra Fourier input. The full
support bound and both contraction bounds come from the hypotheses. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology MeasureTheory Measure Finset
  PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate PeakFlat.LowPassSchwartz
  PeakFlat.ScaledSimilarityClosure PeakFlat.PeakProjectionClock PeakFlat.PeakProjectionSystem
open scoped ENNReal NNReal
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem actual_peak_system (ν : Measure V) [IsProbabilityMeasure ν]
    (U : I → V ≃ₗᵢ[ℝ] V) (b : I → V) (p r : I → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1) (hr : ∀ i, 0<r i ∧ r i<1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => r i • U i x+b i))
    (hSpan : affineSpan ℝ ν.support=⊤) (hθ : 0<peakHeight ν) :
    ∃ T : PeakSystem I V, T.F=fourier ν ∧ T.θ=peakHeight ν ∧ T.p=p ∧ T.r=r ∧
      (∀ i, T.L i=(r i • (U i).toContinuousLinearEquiv.toContinuousLinearMap).adjoint) ∧
      (∀ i x, T.c i x=phase x (b i)) ∧ ∃ x, T.Extremal x := by
  have hn : (univ : Finset I).Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hm
  let A (i : I) := r i • (U i).toContinuousLinearEquiv.toContinuousLinearMap
  have hR (i : I) : adjointRatio (A i) (r i) := adjointRatio_scaled_isometry (U i) (hr i).1.le
  obtain ⟨i,_,hmin⟩ := exists_min_image _ r hn
  obtain ⟨j,_,hmax⟩ := exists_max_image _ r hn
  have hlo (k) := hmin k (mem_univ k)
  have hhi (k) := hmax k (mem_univ k)
  have hA (k) : ‖A k‖ ≤ r j := by
    apply le_trans _ (hhi k)
    rw [← ContinuousLinearMap.adjoint.norm_map (A k)]
    exact (A k).adjoint.opNorm_le_bound (hr k).1.le (fun x => (hR k x).le)
  obtain ⟨Q,_,hQ⟩ := support_bound ν A b p (fun k => (hp k).le) hm hν
    (hr j).1.le (hr j).2 hA
  obtain ⟨T,hF,hθ',_⟩ := fourier_model ν hθ A b p hp hm hν r hR
    (hr i).1 (hr j).1.le (hr j).2 hlo hhi Q hQ hSpan
  obtain ⟨x,hx,hpeak⟩ := exists_extremizing_fourier_sequence ν
  let T' : PeakSystem I V := {
    F := fourier ν
    p := p
    L := fun k => (A k).adjoint
    c := fun k y => phase y (b k)
    r := r
    a := r i
    β := r j
    θ := peakHeight ν
    p_pos := hp
    mass := hm
    a_pos := (hr i).1
    β_lt := (hr j).2
    lower := hlo
    upper := hhi
    ratio := hR
    char_add := fun k y z => phase_add y z (b k)
    char_unit := fun _ _ => phase_norm _ _
    bounded := by rw [← hF]; exact T.bounded
    normalized := by rw [← hF]; exact T.normalized
    regular := by rw [← hF]; exact T.regular
    eqn := fun y => by
      simpa only [mul_assoc] using
        (fourier_similarity_equation univ p A b ν (fun k _ => (hp k).le) hν y).symm
    θ_pos := hθ
    tail := by rw [← hF,← hθ']; exact T.tail
    gap := by rw [← hF]; exact T.gap
  }
  exact ⟨T',rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,x,hx,hpeak⟩

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem actual_offsets (T : PeakSystem I V) (b : I → V) (i₀ : I) (hb : b i₀=0)
    (hc : ∀ i x, T.c i x=phase x (b i)) :
    Presentation.Offsets (fun i => (peakSpace T).orthogonalProjection (b i)) i₀ := by
  refine ⟨by simp only [hb,map_zero],fun i x => ?_⟩
  rw [hc,phase_orthogonal_inclusion]

end PeakLink
