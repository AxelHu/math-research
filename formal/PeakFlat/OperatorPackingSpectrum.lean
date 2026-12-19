import PeakFlat.RankOneProductLower
import PeakFlat.NormalizedLowerSpectrum

/-! A finite operator representation of the actual subset-sum
Fourier values discharges the peak-packing assumption. This is the
bridge between rank-one block estimates and the actual volume. -/
noncomputable section
namespace PeakFlat.OperatorPackingSpectrum
open MeasureTheory Measure Filter Set Metric Module
open PeakFlat.RankOneProductLower PeakFlat.NormalizedLowerSpectrum PeakFlat.Packing
  PeakFlat.ActualFourierLaw PeakFlat.ActualSpectrumUpperRate PeakFlat.ActualMeshRate
open scoped NNReal ENNReal RealInnerProductSpace Pointwise
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
variable {S : Type*} [Fintype S]

omit [FiniteDimensional ℝ V] [BorelSpace V] [Nontrivial V] in
theorem geometric_peaks_from_rank_one_transfers (ν : Measure V) (π : S→ℝ)
    (hπ : ∀ i,0≤π i) (hMass : ∑ i,π i=1) (initial : S) {t θ : ℝ} (ht : 0<t) (htθ : t<θ)
    (hBlocks : ∀ δ>0,∃ (ξ : ℕ→V) (s c : ℝ), 4≤s ∧ 4≤c ∧
      (∀ n,‖ξ n‖=c*s^n) ∧ ∀ F : Finset ℕ,∃ (ms : List ((S→ℂ)→L[ℂ](S→ℂ))),
      ms.length=F.card ∧
      (∀ M∈ms,‖M-(θ:ℂ) • projection π hπ hMass‖≤δ) ∧
      ‖(ms.foldr (fun M z=>M z) (fun _=>1)) initial‖≤‖fourier ν (position ξ F)‖) :
    ∃ (ξ : ℕ→V) (s c : ℝ),4≤s ∧ 4≤c ∧ (∀ n,‖ξ n‖=c*s^n) ∧
      ∀ F : Finset ℕ,t^F.card≤‖fourier ν (position ξ F)‖ := by
  obtain ⟨δ,hδ,hRank⟩ := near_rank_one_product_lower π hπ hMass ht htθ
  obtain ⟨ξ,s,c,hs,hc,hξ,H⟩ := hBlocks δ hδ
  refine ⟨ξ,s,c,hs,hc,hξ,fun F=>?_⟩
  obtain ⟨ms,hm,hBlock,hFourier⟩ := H F
  exact (hm ▸ hRank ms hBlock initial).trans hFourier

#print axioms geometric_peaks_from_rank_one_transfers
end PeakFlat.OperatorPackingSpectrum
