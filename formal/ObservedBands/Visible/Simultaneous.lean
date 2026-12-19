import ObservedBands.Visible.WeightedSparse

/-! A characterization for arbitrary compactly supported probabilities
and its application to a finite system of contracting similarities. -/

noncomputable section
namespace Visible
open MeasureTheory Real Finset Filter Topology Metric Set PeakFlat.ActualFourierLaw
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {ν : Measure V} [IsProbabilityMeasure ν]

omit [BorelSpace V] [FiniteDimensional ℝ V] [IsProbabilityMeasure ν] in
theorem sparse_of_weighted {K : Set V} (h : WeightedSparse ν K) : Sparse ν := by
  intro ε hε
  obtain ⟨β,hβ,hG⟩ := h ε hε
  refine ⟨β,hβ,?_⟩
  filter_upwards [hG 1] with M hM
  obtain ⟨G,hG,h⟩ := hM
  have ha : Amplitude K (fun _ => 1) 1 :=
    ⟨zero_le_one,fun _ _ => (norm_one (α:=ℂ)).le,fun _ _ _ _ => by simp⟩
  refine ⟨G,hG,?_⟩
  intro x hx hm
  by_contra hn
  have he := h x (by simpa using hx) hn _ _ ha
  simp only [transform,one_mul,←fourier_eq_integral] at he
  exact (not_lt.mpr he) hm

theorem sparse_iff (hc : IsCompact ν.support) :
    Sparse ν ↔ WeightedSparse ν ν.support := by
  obtain ⟨Q,hQ⟩ := hc.isBounded.subset_closedBall (0:V)
  refine ⟨fun h => sparse_transfer h hc ν.support_mem_ae
    (by positivity : 0 < |Q|+1) ?_,sparse_of_weighted⟩
  exact fun x hx => (mem_closedBall_zero_iff.mp (hQ hx)).trans
    (by linarith only [le_abs_self Q])

variable [Nontrivial V]

theorem self_similar_tests {I : Type*} [Fintype I] (ν : Measure V) [IsProbabilityMeasure ν]
    (U : I → V ≃ₗᵢ[ℝ] V) (b : I → V) (p r : I → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1) (hr : ∀ i, 0<r i ∧ r i<1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => r i • U i x+b i))
    (hSpan : affineSpan ℝ ν.support=⊤) : WeightedSparse ν ν.support := by
  obtain ⟨⟨Q,hQ,hs⟩,h⟩ := PeakBridge.fourier_peak_flattening ν U b p r hp hm hr hν hSpan
  have hc : IsCompact ν.support := (isCompact_closedBall (0:V) (Q:ℝ)).of_isClosed_subset
    Measure.isClosed_support (fun x hx => mem_closedBall_zero_iff.mpr (hs x hx))
  exact (sparse_iff hc).mp (sparse_of_limits (h Q hQ hs).spectrum)

end Visible
