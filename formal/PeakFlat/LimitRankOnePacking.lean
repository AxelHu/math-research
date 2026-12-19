import PeakFlat.RankOneProductLower
import PeakFlat.FiniteTransferResidual
import PeakFlat.ActualFourierLaw
import PeakFlat.Packing

/-! A long finite final interval is sufficient for peak packing:
all finite transfer products have a uniform lower bound, which
survives the actual Fourier limit. -/
noncomputable section
namespace PeakFlat.LimitRankOnePacking
open Filter Topology Finset
open PeakFlat.RankOneProductLower PeakFlat.LabeledPhaseTransfer
  PeakFlat.ActualFourierLaw PeakFlat.Packing
open MeasureTheory
variable {S : Type*} [Fintype S]

theorem final_interval_limit_lower (π : S→ℝ) (hπ : ∀ i,0≤π i) (hMass : ∑ i,π i=1)
    {t θ : ℝ} (ht : 0<t) (htθ : t<θ) :
    ∃ δ>0,∀ (i : S) (k : ℕ) (z : ℂ) (A : ℕ→(S→ℂ)→L[ℂ](S→ℂ)),
      Tendsto (fun N=>products A 0 N (fun _=>1) i) atTop (𝓝 z) →
      (∀ᶠ N in atTop,∃ (ms : List ((S→ℂ)→L[ℂ](S→ℂ))),
        ms.length=k ∧ (∀ M∈ms,‖M-(θ:ℂ) • projection π hπ hMass‖≤δ) ∧
        products A 0 N (fun _=>1)=ms.foldr (fun M v=>M v) (fun _=>1)) →
      t^k≤‖z‖ := by
  obtain ⟨δ,hδ,H⟩ := near_rank_one_product_lower π hπ hMass ht htθ
  refine ⟨δ,hδ,fun i k z A hz hPrefix=>?_⟩
  apply ge_of_tendsto ((continuous_norm.tendsto z).comp hz)
  filter_upwards [hPrefix] with N hN
  obtain ⟨ms,hm,hM,hIdentity⟩ := hN
  have H' := H ms hM i
  rw [hm,←hIdentity] at H'
  exact H'

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

theorem actual_geometric_peaks_from_final_blocks (ν : Measure V) (π : S→ℝ)
    (hπ : ∀ i,0≤π i) (hMass : ∑ i,π i=1) (initial : S) {t θ : ℝ} (ht : 0<t) (htθ : t<θ)
    (hBlocks : ∀ δ>0,∃ (ξ : ℕ→V) (s c : ℝ), 4≤s ∧ 4≤c ∧
      (∀ n,‖ξ n‖=c*s^n) ∧ ∀ F : Finset ℕ,∃ (A : ℕ→(S→ℂ)→L[ℂ](S→ℂ)) (z : ℂ),
      ‖z‖≤‖fourier ν (position ξ F)‖ ∧
      Tendsto (fun N=>products A 0 N (fun _=>1) initial) atTop (𝓝 z) ∧
      ∀ᶠ N in atTop,∃ (ms : List ((S→ℂ)→L[ℂ](S→ℂ))),
        ms.length=F.card ∧ (∀ M∈ms,‖M-(θ:ℂ) • projection π hπ hMass‖≤δ) ∧
        products A 0 N (fun _=>1)=ms.foldr (fun M v=>M v) (fun _=>1)) :
    ∃ (ξ : ℕ→V) (s c : ℝ),4≤s ∧ 4≤c ∧ (∀ n,‖ξ n‖=c*s^n) ∧
      ∀ F : Finset ℕ,t^F.card≤‖fourier ν (position ξ F)‖ := by
  obtain ⟨δ,hδ,H⟩ := final_interval_limit_lower π hπ hMass ht htθ
  obtain ⟨ξ,s,c,hs,hc,hξ,h⟩ := hBlocks δ hδ
  refine ⟨ξ,s,c,hs,hc,hξ,fun F=>?_⟩
  obtain ⟨A,z,hn,hLim,hP⟩ := h F
  exact (H initial F.card z A hLim hP).trans hn

#print axioms actual_geometric_peaks_from_final_blocks
end PeakFlat.LimitRankOnePacking
