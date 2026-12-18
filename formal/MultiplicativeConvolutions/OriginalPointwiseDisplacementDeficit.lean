import MultiplicativeConvolutions.ActualConditionalDisplacementDeficit
import MultiplicativeConvolutions.ProjectionGridAmbiguity
import MultiplicativeConvolutions.OriginalProjectedConditionalGrid

/-! The projected entropy gain, less a uniform bounded projection
ambiguity, yields the needed pointwise displacement deficit for real
clock labels. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
open MeasureTheory Filter Set
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.OriginalProjectedConditionalGrid
open MultiplicativeConvolutions.ActualConditionalDisplacementDeficit
open MultiplicativeConvolutions.ProjectionGridAmbiguity
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

def projectedObservation (T : J→J→ℝ) : J→I→ℝ := fun j i=>∑ k,T j k*P k i

theorem scaled_obs_comp_projection (T : J→J→ℝ) (v : State I) (a : ℝ) (x : Letters m) :
    matrixRead T (fun j=>a*obs P C v x j)=(fun j=>a*obs (projectedObservation P T) C v x j) := by
  rw [matrixRead_scaled]
  unfold obs projectedObservation
  rw [matrixRead_composition]

omit [Fintype J] in
theorem original_unclipped_label_support (hB : ∀ j,diameterBudget P C j≤B) (v : State I)
    (hv : validSlope v) (hDelay : ∀ i,0≤(v i).1) (r : ℝ) (x : Letters m) (j : J) :
    -(radius B r : ℝ)≤Real.exp r*obs P C v x j ∧ Real.exp r*obs P C v x j≤(radius B r : ℝ) := by
  have hS (i : I) : |(v i).2|≤1 := by rw [hv i]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hDelay i))
  have hRd := (readout_bound P C v hS x j).trans (hB j)
  have hMul := mul_le_mul_of_nonneg_left hRd (Real.exp_pos r).le
  have hR := radius_bound B r
  have hNonneg : 0≤Real.exp r * (B:ℝ) := mul_nonneg (Real.exp_pos r).le (Nat.cast_nonneg _)
  apply abs_le.mp
  rw [abs_mul,abs_of_pos (Real.exp_pos r)]
  linarith only [hMul,hR,hNonneg]

set_option maxHeartbeats 1000000 in
theorem original_pointwise_displacement_deficit (hB : ∀ j,diameterBudget P C j≤B) (v : State I)
    (hv : validSlope v) (hDelay : ∀ i,0≤(v i).1) (cal : Flat V) (t r : ℝ)
    (T : J→J→ℝ) (H : ℕ) (hT : ∀ j,∑ k,|T j k|≤(H:ℝ)) (U L : ℝ)
    (hUpper : conditionalEntropy (joint (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal)
      (clockGridLabel P C B t v) (clockGridLabel P C B (t+r) v))≤U)
    (hLower : L≤conditionalEntropy (joint (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal)
      (clockGridLabel P C B t v) (clockGridLabel (projectedObservation P T) C B (t+r) v))) :
    let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
    conditionalEntropy (joint Q
      (fun x=>(clockGridLabel P C B t v x,clockGridLabel (projectedObservation P T) C B (t+r) v x))
      (clockGridLabel P C B (t+r) v))≤U-L+Real.log ((2*(H+1)+1)^(Fintype.card J):ℕ) := by
  intro Q
  obtain ⟨S,hS,hList⟩ := projection_grid_list T (radius B (t+r)) (radius B (t+r)) H hT
  apply actual_deficit_after_extra_readout Q _ _ _ (measurable_clockGridLabel P C B t v)
    (measurable_clockGridLabel P C B (t+r) v)
    (measurable_clockGridLabel (projectedObservation P T) C B (t+r) v)
    U L hUpper hLower S _ hS
  apply Eventually.of_forall
  intro x
  let y (j : J) := Real.exp (t+r)*obs P C v x j
  have h := hList y (original_unclipped_label_support P C B hB v hv hDelay (t+r) x)
  have hR := scaled_obs_comp_projection P C T v (Real.exp (t+r)) x
  change floorWord (radius B (t+r))
    (fun j=>Real.exp (t+r)*obs (projectedObservation P T) C v x j)∈S (floorWord (radius B (t+r)) y)
  rw [←hR]
  exact h

end MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
