import PeakFlat.LabeledRenewalPrimitivity
import PeakFlat.FiniteStationaryProbability
import PeakFlat.ActualGaugedRenewalMixing

/-! The exact labeled-chain mixing theorem: positive power and
stationary probability are derived rather than caller assumptions. -/
noncomputable section
namespace PeakFlat.LabeledRenewalMixing
open PeakFlat.MarkovMinorization PeakFlat.PrimitiveMarkovBlocks PeakFlat.PositiveMarkovPowers
  PeakFlat.LabeledRenewalPrimitivity PeakFlat.TransitMarkovKernel
  PeakFlat.FiniteStationaryProbability PeakFlat.ActualGaugedRenewalMixing
variable {I K : Type*} [Fintype I] [Fintype K]

theorem labeled_gauged_fourier_mixes (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K)
    (hd : ∀ i,0<d i) (hp : ∀ i,0<p i) (hMass : ∑ i,p i=1)
    (base : K) (ht : ∀ i j,∃ w,wordEnd R w i=j)
    (w : List (I⊕I)) (hEnd : wordEnd R w base=base) (hClock : wordClock d w=1)
    (z u : ℤ→K→ℂ) (a b : ℤ→K→I→ℂ)
    (hz : ∀ n k,‖z n k‖≤1) (hu : ∀ n k,‖u n k‖=1)
    (hg : ∀ n k i,u n k=b n k i*u (n-d i) (R i k))
    (hRec : ∀ n k,z n k=∑ i,(p i:ℂ)*(a n k i*z (n-d i) (R i k)))
    {E q : ℝ} (hE : 0≤E) (hq : 0≤q) (hq₁ : q<1)
    (hError : ∀ (n : ℕ) k i,‖a ((n:ℤ)+1) k i-b ((n:ℤ)+1) k i‖≤E*q^n) :
    ∃ (D : ℕ) (c : ℂ) (B σ : ℝ), 0<D ∧ 0≤B ∧ 0<σ ∧ σ<1 ∧
      ∀ (n : ℕ) k, ‖z n k/u n k-c‖ ≤ B*σ^(n/D) := by
  letI : Nonempty K := ⟨base⟩
  letI : Nonempty (State K d) := ⟨Sum.inl base⟩
  let P := kernel d R p
  have hP : ∀ i j,0≤P i j := kernel_nonneg _ _ _ (fun i=>(hp i).le)
  have hRows : ∀ i,∑ j,P i j=1 := kernel_row_mass _ _ _ hMass
  obtain ⟨D,hD,hDPos⟩ := actual_transit_kernel_positive_power d R p hp hd base ht w hEnd hClock
  obtain ⟨π,hπ,hSum,hpiInv⟩ := finite_stationary_probability P hP hRows
  obtain ⟨c,B,σ,hB,hσ,hσ₁,H⟩ := gauged_renewal_mixes p d R hd (fun i=>(hp i).le) hMass
    z u a b hz hu hg hRec hE hq hq₁ hError (power P D) π
    hπ hSum (hDPos D le_rfl) (power_rows P hRows D) (power_stationary P π hpiInv D)
    D hD (power_step_eq_iterate P D)
  exact ⟨D,c,B,σ,hD,hB,hσ,hσ₁,H⟩

#print axioms labeled_gauged_fourier_mixes
end PeakFlat.LabeledRenewalMixing
