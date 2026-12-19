import MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
import MultiplicativeConvolutions.ReportRegularity

/-! Measurability and a scale-independent integrable bound for the
actual (word-count type, prefix grid) entropy at variable calendar cuts. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalTaggedReportMean
open MeasureTheory Set
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportRegularity
open MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
open MultiplicativeConvolutions.ExchangeShiftGeometry
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarInformationBounds
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)

omit [∀ i,NeZero (m i)] in
theorem measurable_countCode (k : I→ℕ) (w : Prefix k (fun i=>Fin (m i))) :
    Measurable (fun cal : Flat V=>countCode cal w) := by
  let F (u : Prefix k V) : CountCode V m k := fun c=>
    ⟨(Finset.univ.filter (fun a : Σ i,Fin (k i)=>(⟨a.1,u a,w a⟩ : WeightLetter V m)=c)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)⟩
  exact (measurable_of_countable F).comp (measurable_pre k)

theorem measurable_taggedSumAt (k : I→ℕ) (n a : ℝ) (q : ℕ) :
    Measurable (fun z : State I×Flat V=>taggedSum P C μ g z.1 z.2 k n a q) := by
  apply Finset.measurable_sum
  intro i _
  apply measurable_H
  · intro w
    exact (measurable_stoppedPrefixWeight μ g k w).comp measurable_snd
  · intro w
    apply ((measurable_countCode k w).comp measurable_snd).prodMk
    apply measurable_pi_lambda
    intro j
    apply Measurable.floor
    apply Measurable.add_const
    apply Measurable.const_mul
    exact (measurable_pi_apply j).comp ((measurable_translatedPrefixCenter P C n k w).comp measurable_fst)

def taggedAt (n a : ℝ) (q : ℕ) (z : State I×Flat V) : ℝ :=
  taggedSum P C μ g z.1 z.2 (calCut e hδ hE n (fun i=>(z.1 i).1) z.2) n a q

theorem measurable_taggedAt (n a : ℝ) (q : ℕ) :
    Measurable (taggedAt P C μ g e hδ hE n a q) := by
  let F : (I→ℕ)×(State I×Flat V)→ℝ := fun z=>taggedSum P C μ g z.2.1 z.2.2 z.1 n a q
  have hF : Measurable F := measurable_from_prod_countable_right (fun k=>measurable_taggedSumAt P C μ g k n a q)
  change Measurable (fun z : State I×Flat V=>F (calCut e hδ hE n (fun i=>(z.1 i).1) z.2,z))
  exact hF.comp ((measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) n).prodMk measurable_id)

omit [Fintype J] in
theorem taggedAt_band (n a : ℝ) (q : ℕ) (z : State I×Flat V) (hz : ∀ i,0≤(z.1 i).1) :
    0≤taggedAt P C μ g e hδ hE n a q z ∧ taggedAt P C μ g e hδ hE n a q z≤(q:ℝ)*wordBudget m δ n := by
  let k := calCut e hδ hE n (fun i=>(z.1 i).1) z.2
  let p := stoppedPrefixWeight μ g k z.2
  have hc := Fintype.card_le_of_injective (padWord (m:=m) (cutCap δ n) k)
    (padWord_injective (cutCap δ n) k (calCut_le_cap e hδ hE n z.1 z.2 hz))
  have hL : Real.log (Fintype.card (Prefix k (fun i=>Fin (m i))))≤wordBudget m δ n :=
    Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  let F (i : Fin q) := fun w : Prefix k (fun i=>Fin (m i))=>(countCode z.2 w,shiftLabel q i (fun j=>a*translatedPrefixCenter P C z.1 n 0 w j))
  have hB (i : Fin q) := report_band p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k z.2) (F i)
  change 0≤∑ i,H p (F i) ∧ _≤_
  exact ⟨Finset.sum_nonneg fun i _=>(hB i).1,(Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>(hB i).2.trans hL)).trans_eq (by simp)⟩

end MultiplicativeConvolutions.OriginalTaggedReportMean
