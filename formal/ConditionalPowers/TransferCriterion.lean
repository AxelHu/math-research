import ConditionalPowers.TransferStops
import ConditionalPowers.RawCylinderBand
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.TransferCriterion
open TransferStops OrdinaryStop RawCylinderBand BandDeletion
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

/-- Raw, unnormalized cylinder convolution on a product with arbitrary arm
alphabets. Any actual chosen higher clock gives a valid upper bound at the
old stop, uniformly in the stopping histories and with no cell-count loss. -/
theorem stopped_band (μ : Measure (Addr A)) [IsFiniteMeasure μ]
    (F : Addr A → V) (hF : Measurable F) (d : ∀ i,A i→ℝ)
    (s t : I→ℝ) (hst : ∀ i,s i ≤ t i) (N K : I→ℕ)
    (hN : ∀ i x,s i ≤ elapsed (d i) x (N i)) (hK : ∀ i x,t i ≤ elapsed (d i) x (K i))
    (pad : ∀ i,A i) (ψ : V→ℂ) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ x,‖ψ x‖ ≤ B) :
    (∑ w : Words A N, bandNorm ψ (restrictedObs μ F (read d s N hN pad) w)) ≤
      ∑ w : Words A K, bandNorm ψ (restrictedObs μ F (read d t K hK pad) w) := by
  classical
  obtain ⟨p,hp⟩ := factors d s t hst N K hN hK pad
  simpa using
    (coarse_le_fine μ F hF (read d s N hN pad) (read d t K hK pad)
      (measurable_read _ _ _ _ _) p hp ψ hψ B hB Finset.univ)

/-- The measure may already be restricted to any specified ancestor cylinder.
The criterion chooses its relative scale after summing, without allowing the
choice to depend on a sampled address. This supplies the dyadic aggregate
bound below that chosen stop from actual restriction laws. -/
theorem above_cutoff (μ : Measure (Addr A)) [IsFiniteMeasure μ]
    (F : Addr A → V) (hF : Measurable F) (d : ∀ i,A i→ℝ)
    (ε : ℝ) (hε : 0 < ε) (U : Finset ℝ) (hU : ∀ u ∈ U, 0≤u ∧ u≤ε/(2+2*ε))
    (n j : ℕ) (hj : ⌈(1+ε)*n/Real.log 2⌉₊ ≤ j) (N : I→ℕ)
    (hN : ∀ i x,(n:ℝ) ≤ elapsed (d i) x (N i))
    (K : ℝ→I→ℕ) (hK : ∀ u i x,(1-u)*((j:ℝ)*Real.log 2) ≤ elapsed (d i) x (K u i))
    (pad : ∀ i,A i) (ψ : V→ℂ) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ x,‖ψ x‖ ≤ B) (D : ℝ≥0∞)
    (hgain : ∃ u ∈ U, (∑ w : Words A (K u), bandNorm ψ
      (restrictedObs μ F (read d (fun _ => (1-u)*((j:ℝ)*Real.log 2)) (K u) (hK u) pad) w)) ≤ D) :
    (∑ w : Words A N, bandNorm ψ (restrictedObs μ F (read d (fun _ => n) N hN pad) w)) ≤ D := by
  obtain ⟨u,hu,hgain⟩ := hgain
  exact (stopped_band μ F hF d (fun _ => n) (fun _ => (1-u)*((j:ℝ)*Real.log 2))
    (fun _ => cutoff hε (hU u hu).1 (hU u hu).2 n j hj) N (K u) hN (hK u) pad ψ hψ B hB).trans hgain

#print axioms above_cutoff
end ConditionalPowers.TransferCriterion
