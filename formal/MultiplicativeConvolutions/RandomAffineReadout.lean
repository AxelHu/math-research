import MultiplicativeConvolutions.AffinePrefixReport
import MultiplicativeConvolutions.AffineInterceptGrid
import MultiplicativeConvolutions.ReportRegularity

/-! Joint measurability when the projection matrix is itself random.  The true integer-grid prefix entropy is jointly measurable in the
state, calendar and shift, without imposing a clipping cutoff. -/
noncomputable section
namespace MultiplicativeConvolutions.RandomAffineReadout
open MeasureTheory Set
open MultiplicativeConvolutions.AffineInterceptGrid
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ClockMatrixObservations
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
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)

open MultiplicativeConvolutions.AffinePrefixReport
variable {Z : Type*} [MeasurableSpace Z]

omit [Fintype J] in
theorem measurable_moving_affineRead (n : ℝ) (k : I→ℕ) (w : Prefix k (fun i=>Fin (m i)))
    (P : Z→J→I→ℝ) (hP : Measurable P) (v : Z→State I) (hv : Measurable v) :
    Measurable (fun z=>affineRead (P z) C (v z) n w) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hP)).mul
    (((measurable_snd.comp (measurable_pi_apply i)).comp hv).mul_const _)

theorem measurable_moving_affineAt (n a : ℝ) (P : Z→J→I→ℝ) (hP : Measurable P)
    (F : Z→State I×Flat V) (hF : Measurable F) (u : Z→J→ℝ) (hu : Measurable u) :
    Measurable (fun z=>affineAt (P z) C μ g e hδ hE n a (F z) (u z)) := by
  let B (k : I→ℕ) (z : Z) := affineRaw (P z) C μ g (F z).1 (F z).2 k n a (u z)
  have hB (k : I→ℕ) : Measurable (B k) := by
    apply measurable_H
    · intro w
      exact (measurable_stoppedPrefixWeight μ g k w).comp (measurable_snd.comp hF)
    · intro w
      apply measurable_pi_lambda
      intro j
      apply Measurable.floor
      apply Measurable.add _ ((measurable_pi_apply j).comp hu)
      apply Measurable.const_mul
      exact (measurable_pi_apply j).comp (measurable_moving_affineRead C n k w P hP
        (fun z=>(F z).1) (measurable_fst.comp hF))
  let G (z : (I→ℕ)×Z) := B z.1 z.2
  have hG : Measurable G := measurable_from_prod_countable_right hB
  let L (z : Z) := calCut e hδ hE n (fun i=>((F z).1 i).1) (F z).2
  have hL : Measurable L := (measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) n).comp hF
  change Measurable (fun z=>G (L z,z))
  exact hG.comp (hL.prodMk measurable_id)

end MultiplicativeConvolutions.RandomAffineReadout
