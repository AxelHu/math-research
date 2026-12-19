import MultiplicativeConvolutions.ErasedLineDecode
import MultiplicativeConvolutions.RawPrefixReadout
import MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit

/-! Actual conditional stopped words: erasing a line costs at most one natural unit of entropy per unit of clock time plus a fixed constant. -/
noncomputable section
namespace MultiplicativeConvolutions.PhysicalLineErasure
open MeasureTheory Set
open MultiplicativeConvolutions.TaggedEndpointLists
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportRegularity
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ErasedLineDecode
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
open MultiplicativeConvolutions.TransverseProjectionFamily
open MultiplicativeConvolutions.ProjectionGridAmbiguity
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.EntropyGridGrowth
open MultiplicativeConvolutions.RawPrefixReadout
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)


private theorem log_card_coherent {X : Type*} (a b : Fintype X) :
    Real.log ((@Fintype.card X a):ℝ)=Real.log ((@Fintype.card X b):ℝ) := by rw [Subsingleton.elim a b]

theorem rawAt_line_erasure (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
    (z : J→ℝ) (k₀ : J) (hz : z k₀≠0) (M : ℕ) (hM : ∀ j,1+2*|z j/z k₀|≤(M:ℝ))
    (n : ℝ) (hn : 0≤n) (c : State I×Flat V) (hS : ∀ i,|(c.1 i).2|≤1) :
    rawAt P C μ g e hδ hE n 1 c 0 ≤ rawAt (projectedObservation P (transverse z)) C μ g e hδ hE n 1 c 0+
      n+Real.log (4*(B:ℝ)+3)+Real.log ((2*(M+1)+1)^(Fintype.card J):ℕ) := by
  let k := calCut e hδ hE n (fun i=>(c.1 i).1) c.2
  let p := stoppedPrefixWeight μ g k c.2
  let X := translatedPrefixCenter P C c.1 n 0 (k:=k)
  let Y := translatedPrefixCenter (projectedObservation P (transverse z)) C c.1 n 0 (k:=k)
  have hRad := radius_bound B n
  have hX (w) : |X w k₀|≤(radius B n:ℝ) := by
    change |Real.exp (n+0)*matrixRead P (centerFromWord C c.1 w) k₀|≤_
    rw [abs_mul,add_zero,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left ((prefix_center_bound P C c.1 hS w k₀).trans (hB _)) (Real.exp_pos _).le).trans
      (by nlinarith only [hRad,mul_nonneg (Real.exp_pos n).le (Nat.cast_nonneg B : 0≤(B:ℝ))])
  have hY (w) : matrixRead (transverse z) (X w)=Y w := by
    change matrixRead (transverse z) (fun j=>Real.exp (n+0)*matrixRead P (centerFromWord C c.1 w) j)=_
    rw [matrixRead_scaled,matrixRead_composition]
    rfl
  have hL := line_grid_entropy z k₀ hz p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k c.2)
    X (radius B n) M hX hM
  simp only [hY] at hL
  have hG := log_grid_growth Unit B hn
  simp only [Fintype.card_unit,Nat.cast_one,one_mul,logGridSize] at hG
  change H p (fun w=>shiftedIndex 1 0 (X w))≤H p (fun w=>shiftedIndex 1 0 (Y w))+_
    +Real.log (4*(B:ℝ)+3)+Real.log ((2*(M+1)+1)^(Fintype.card J):ℕ)
  have he (x : J→ℝ) : shiftedIndex 1 0 x=gridIndex 1 x := by funext j; simp [shiftedIndex,gridIndex]
  simp_rw [he]
  rw [add_assoc (H p (fun w=>gridIndex 1 (Y w))) n]
  exact hL.trans (add_le_add (add_le_add le_rfl ((log_card_coherent _ _).le.trans hG)) le_rfl)

end MultiplicativeConvolutions.PhysicalLineErasure
