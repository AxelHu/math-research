import PeakFlat.PrimitiveMarkovBlocks
import PeakFlat.RenewalGaugeCocycle
import PeakFlat.TransitMarkovKernel

/-! Once the actual timed renewal chain has a positive Markov power,
the Fourier recursion in a unit phase gauge mixes with a geometric
error. All approximation error comes from the edge-phase estimates. -/
noncomputable section
namespace PeakFlat.ActualGaugedRenewalMixing
open Filter Topology PeakFlat.RenewalGaugeCocycle PeakFlat.MarkovMinorization
  PeakFlat.PrimitiveMarkovBlocks PeakFlat.TransitMarkovKernel
variable {I K : Type*} [Fintype I] [Fintype K] [Nonempty K]

theorem gauged_renewal_mixes (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K)
    (hd : ∀ i,0<d i) (hp : ∀ i,0≤p i) (hMass : ∑ i,p i=1)
    (z u : ℤ→K→ℂ) (a b : ℤ→K→I→ℂ)
    (hz : ∀ n k,‖z n k‖≤1) (hu : ∀ n k,‖u n k‖=1)
    (hg : ∀ n k i,u n k=b n k i*u (n-d i) (R i k))
    (hRec : ∀ n k,z n k=∑ i,(p i:ℂ)*(a n k i*z (n-d i) (R i k)))
    {E q : ℝ} (hE : 0≤E) (hq : 0≤q) (hq₁ : q<1)
    (hError : ∀ (n : ℕ) k i,‖a ((n:ℤ)+1) k i-b ((n:ℤ)+1) k i‖≤E*q^n)
    (Q : State K d→State K d→ℝ) (π : State K d→ℝ)
    (hπ : ∀ i,0≤π i) (hSum : ∑ i,π i=1)
    (hQ : ∀ i j,0<Q i j) (hQR : ∀ i,∑ j,Q i j=1)
    (hQStat : ∀ j,∑ i,π i*Q i j=π j)
    (D : ℕ) (hD : 0<D) (hIter : ∀ v,step Q v=iterate (kernel d R p) D v) :
    ∃ (c : ℂ) (B σ : ℝ), 0≤B ∧ 0<σ ∧ σ<1 ∧
      ∀ (n : ℕ) k, ‖z n k/u n k-c‖ ≤ B*σ^(n/D) := by
  let v (n : ℤ) (k : K) := z n k/u n k
  let w (n : ℕ) := timed d R v n
  let err (n : ℕ) := w (n+1)-step (kernel d R p) (w n)
  have hW (n : ℕ) : w (n+1)=step (kernel d R p) (w n)+err n := by dsimp [err]; abel
  have hE' (n : ℕ) : ‖err n‖ ≤ E*q^n := by
    simp only [err,w,Nat.cast_add,Nat.cast_one]
    apply timed_forcing_bound d R p v hd (n:ℤ) _ (mul_nonneg hE (pow_nonneg hq n))
    intro k
    exact gauged_renewal_error p d R z u a b hp hMass hz hu hg hRec _ k _ (hError n k)
  letI : Nonempty (State K d) := ⟨Sum.inl (Classical.choice ‹Nonempty K›)⟩
  obtain ⟨c,B,σ,hB,hσ,hσ₁,h⟩ := forced_primitive_convergence (kernel d R p) Q π
    hπ hSum (kernel_nonneg d R p hp) (kernel_row_mass d R p hMass) hQ hQR hQStat D hD
    hIter hE hq hq₁ w err hW hE'
  exact ⟨c,B,σ,hB,hσ,hσ₁,fun n k=>h n (Sum.inl k)⟩

#print axioms gauged_renewal_mixes
end PeakFlat.ActualGaugedRenewalMixing
