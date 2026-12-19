import MultiplicativeConvolutions.AffineInterceptGrid
import MultiplicativeConvolutions.ReportRegularity

/-! The true integer-grid prefix entropy is jointly measurable in the
state, calendar and shift, without imposing a clipping cutoff. -/
noncomputable section
namespace MultiplicativeConvolutions.AffinePrefixReport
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
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)

omit [Fintype J] in
theorem measurable_affineRead (n : ℝ) (k : I→ℕ) (x : Prefix k (fun i=>Fin (m i))) :
    Measurable (fun v=>affineRead P C v n x) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul ((measurable_snd.comp (measurable_pi_apply i)).mul_const _)

def affineAt (n a : ℝ) (z : State I×Flat V) (u : J→ℝ) : ℝ :=
  affineRaw P C μ g z.1 z.2 (calCut e hδ hE n (fun i=>(z.1 i).1) z.2) n a u

theorem measurable_affineAt (n a : ℝ) :
    Measurable (fun z : (State I×Flat V)×(J→ℝ)=>affineAt P C μ g e hδ hE n a z.1 z.2) := by
  let Z := (State I×Flat V)×(J→ℝ)
  let B (k : I→ℕ) (z : Z) := affineRaw P C μ g z.1.1 z.1.2 k n a z.2
  have hB (k : I→ℕ) : Measurable (B k) := by
    apply measurable_H
    · intro w
      exact (measurable_stoppedPrefixWeight μ g k w).comp (measurable_snd.comp measurable_fst)
    · intro w
      apply measurable_pi_lambda
      intro j
      apply Measurable.floor
      apply Measurable.add _ ((measurable_pi_apply j).comp measurable_snd)
      apply Measurable.const_mul
      exact (measurable_pi_apply j).comp ((measurable_affineRead P C n k w).comp
        (measurable_fst.comp measurable_fst))
  let F (z : (I→ℕ)×Z) := B z.1 z.2
  have hF : Measurable F := measurable_from_prod_countable_right hB
  let L (z : Z) := calCut e hδ hE n (fun i=>(z.1.1 i).1) z.1.2
  have hL : Measurable L := (measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) n).comp measurable_fst
  change Measurable (fun z : Z=>F (L z,z))
  exact hF.comp (hL.prodMk measurable_id)

omit [Fintype J] in
theorem affineAt_band (n a : ℝ) (z : State I×Flat V) (u : J→ℝ) (hz : ∀ i,0≤(z.1 i).1) :
    0≤affineAt P C μ g e hδ hE n a z u ∧ affineAt P C μ g e hδ hE n a z u≤wordBudget m δ n := by
  let k := calCut e hδ hE n (fun i=>(z.1 i).1) z.2
  let p := stoppedPrefixWeight μ g k z.2
  have hc := Fintype.card_le_of_injective (padWord (m:=m) (cutCap δ n) k)
    (padWord_injective (cutCap δ n) k (calCut_le_cap e hδ hE n z.1 z.2 hz))
  have hL : Real.log (Fintype.card (Prefix k (fun i=>Fin (m i))))≤wordBudget m δ n :=
    Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  have H := report_band p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k z.2)
    (fun w=>shiftedIndex a u (affineRead P C z.1 n w))
  exact ⟨H.1,H.2.trans hL⟩

end MultiplicativeConvolutions.AffinePrefixReport
