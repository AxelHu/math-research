import PeakFlat.ActualSingleBlockConvergence
import PeakFlat.FourierPeaksFromSingleBlocks
import PeakFlat.FiniteStationaryProbability

/-! Actual subset-sum peaks from localized clock data. The stationary
probability, rank-one block convergence and window factors are
derived here; none are assumptions of this bridge. -/
noncomputable section
namespace PeakFlat.PeaksFromLocalizedClock
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.Packing PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.TransitMarkovKernel PeakFlat.ActualLocalPhaseClock PeakFlat.LabeledWindowRank
  PeakFlat.TimedUnweightedTransfer PeakFlat.RankOneProductLower PeakFlat.PositiveMarkovPowers
  PeakFlat.FiniteStationaryProbability PeakFlat.ActualSingleBlockConvergence PeakFlat.FourierPeaksFromSingleBlocks
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

private theorem unweighted_projection_invariance (p : I→ℝ) (d : I→ℕ)
    (R : I→Equiv.Perm K) (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (π : State K d→ℝ) (hπ : ∀ i,0≤π i) (hπ₁ : ∑ j,π j=1)
    (hStat : ∀ j,∑ i,π i*kernel d R p i j=π j) :
    (unweighted p d R hp hm).comp (projection π hπ hπ₁)=projection π hπ hπ₁ ∧
    (projection π hπ hπ₁).comp (unweighted p d R hp hm)=projection π hπ hπ₁ := by
  constructor
  · ext v s
    change (unweighted p d R hp hm) (fun _=>PeakFlat.MarkovMinorization.weighted π v) s =
      PeakFlat.MarkovMinorization.weighted π v
    rw [unweighted_eq_kernel]
    change (∑ j,(kernel d R p s j:ℂ)*PeakFlat.MarkovMinorization.weighted π v) = _
    rw [←sum_mul]
    have H : (∑ j,(kernel d R p s j:ℂ))=1 := by exact_mod_cast kernel_row_mass d R p hm s
    rw [H,one_mul]
  · ext v s
    change PeakFlat.MarkovMinorization.weighted π (unweighted p d R hp hm v)=_
    rw [unweighted_eq_kernel]
    exact PeakFlat.MixedMarkovConvergence.weighted_stationary_step _ _ hStat _

theorem actual_peaks_from_localized_clock
    (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K)
    {c s : ℝ} (hc : 0<c) (hs : 1<s) (hRadius : ∀ n : ℕ,‖ω n k‖=c*s^n)
    {C q θ : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hHeight : Tendsto (fun n : ℕ=>fourier ν (ω n k)/u n k) atTop (𝓝 (θ:ℂ)))
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (D : ℕ) (hD : 0<D) (hPos : ∀ i j,0<power (kernel d R p) D i j) :
    ∀ t,0<t → t<θ → ∃ (ξ : ℕ→V) (s' c' : ℝ),4≤s' ∧ 4≤c' ∧ (∀ n,‖ξ n‖=c'*s'^n) ∧
      ∀ F : Finset ℕ,t^F.card≤‖fourier ν (position ξ F)‖ := by
  letI : Nonempty (State K d) := ⟨Sum.inl k⟩
  obtain ⟨π,hπ,hπ₁,hStat⟩ := finite_stationary_probability (kernel d R p)
    (kernel_nonneg d R p hp) (kernel_row_mass d R p hm)
  obtain ⟨hL,hR⟩ := unweighted_projection_invariance p d R hp hm π hπ hπ₁ hStat
  have hCenter := actual_central_block_tendsto p A b ν hp hm hν d R hd ω hω hDecay u hu k
    (θ:ℂ) hHeight hC hq hq₁ hLoc D hD hPos π hπ hπ₁ hStat
  intro t ht htθ
  exact actual_geometric_peaks_from_single_blocks p A b ν hp hm hν d R hd ω hω hDecay u hu k hc hs
    hRadius hC hq.le hq₁ ht htθ hLoc π hπ hπ₁ hL hR hCenter

#print axioms actual_peaks_from_localized_clock
end PeakFlat.PeaksFromLocalizedClock
