import PeakFlat.Bridge.Support
import PeakFlat.Bridge.Uncentering

/-! The two theorems on the initial uncentered self-similar probability.
The support bound, the extreme directions, their reducing subspace,
the discrete character, the clock and the exponential phase estimate
are obtained from the displayed hypotheses. -/

noncomputable section
namespace PeakBridge
open MeasureTheory Measure Finset Filter Topology
  PeakFlat.CenteredLaw PeakFlat.ScaledSimilarityClosure PeakFlat.FourierGaugeTranslation
open scoped ENNReal NNReal

variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- The auxiliary grid bound is available and the assertions hold for every valid choice. -/
def Conclusions (ν : Measure V) : Prop :=
  (∃ Q : ℝ≥0, 0<Q ∧ ∀ x∈ν.support, ‖x‖≤(Q:ℝ)) ∧
  ∀ Q : ℝ≥0, 0<Q → (∀ x∈ν.support, ‖x‖≤(Q:ℝ)) → PaperLimits ν Q

theorem flattening_fin {J : ℕ} (ν : Measure V) [IsProbabilityMeasure ν]
    (A : Fin J → V →L[ℝ] V) (b : Fin J → V) (p r : Fin J → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1) (hr : ∀ i, 0<r i ∧ r i<1)
    (hR : ∀ i, adjointRatio (A i) (r i))
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => A i x+b i))
    (hSpan : affineSpan ℝ ν.support=⊤) : Conclusions ν := by
  have hn : (univ : Finset (Fin J)).Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hm
  obtain ⟨i,_,hmin⟩ := exists_min_image _ r hn
  obtain ⟨j,_,hmax⟩ := exists_max_image _ r hn
  have hlo (k) := hmin k (mem_univ k)
  have hhi (k) := hmax k (mem_univ k)
  have hA (k) : ‖A k‖ ≤ r j := by
    apply le_trans _ (hhi k)
    rw [← ContinuousLinearMap.adjoint.norm_map (A k)]
    exact (A k).adjoint.opNorm_le_bound (hr k).1.le (fun x => (hR k x).le)
  refine ⟨support_bound ν A b p (fun k => (hp k).le) hm hν (hr j).1.le (hr j).2 hA,?_⟩
  intro Q hQ hSupp
  let c := -mean ν
  let S := 2*Q
  have hS : 0<S := mul_pos (by norm_num) hQ
  have hR' : ∀ᵐ x ∂ν, ‖x‖≤(Q:ℝ) := (show ∀ᵐ x ∂ν, x∈ν.support from ν.support_mem_ae).mono hSupp
  have hS' : ∀ᵐ x ∂translate ν c, ‖x‖≤(S:ℝ) := by
    simpa only [translate,c,S,centeredLaw,sub_eq_add_neg,NNReal.coe_mul,NNReal.coe_ofNat]
      using centered_ae_bounded ν hR'
  have hST : ∀ x∈(translate ν c).support, ‖x‖≤(S:ℝ) :=
    fun _ hx => support_subset_of_isClosed
      (isClosed_le (continuous_norm : Continuous (fun x : V=>‖x‖)) continuous_const) hS' hx
  letI := Grid.translate_probability ν c
  exact uncenter ν c hR' hS' (centered_endpoints (translate ν c) A (shiftOffsets A b c) p hp hm
    (translate_similarity_measure ν A b c p hν) r hR (hr i).1 (hr i).2.le (hr j).1.le (hr j).2
    hlo hhi hS hST (centered_mean_zero ν hR') (span_translate ν c hSpan))

/-- Any finite alphabet and the usual similarity maps, as in the paper. -/
theorem fourier_peak_flattening (ν : Measure V) [IsProbabilityMeasure ν]
    (U : I → V ≃ₗᵢ[ℝ] V) (b : I → V) (p r : I → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1) (hr : ∀ i, 0<r i ∧ r i<1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => r i • U i x+b i))
    (hSpan : affineSpan ℝ ν.support=⊤) : Conclusions ν := by
  let e := (Fintype.equivFin I).symm
  let A (i : I) := r i • (U i).toContinuousLinearEquiv.toContinuousLinearMap
  apply flattening_fin ν (A ∘ e) (b ∘ e) (p ∘ e) (r ∘ e) (fun i => hp (e i))
    ((Equiv.sum_comp e p).trans hm) (fun i => hr (e i))
    (fun i => adjointRatio_scaled_isometry (U (e i)) (hr (e i)).1.le) _ hSpan
  exact hν.trans (Equiv.sum_comp e (fun i => ENNReal.ofReal (p i) •
    ν.map (fun x => r i • U i x+b i))).symm

end PeakBridge
