import MultiplicativeConvolutions.ReportListComparison
import MultiplicativeConvolutions.OriginalTaggedReportMean

/-! Remove the type information once, at the coarse endpoint.
Arbitrary known shifts and a possibly finer dyadic mesh are allowed. -/
noncomputable section
namespace MultiplicativeConvolutions.TaggedEndpointLists
open MeasureTheory Set
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
open MultiplicativeConvolutions.OriginalTaggedReportMean
open MultiplicativeConvolutions.ExchangeShiftGeometry
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

def raw (v : State I) (cal : Flat V) (k : I→ℕ) (n a : ℝ) (u : J→ℝ) : ℝ :=
  H (stoppedPrefixWeight μ g k cal) (fun w=>shiftedIndex a u (translatedPrefixCenter P C v n 0 w))

theorem raw_le_fine_tagged (v : State I) (cal : Flat V) (k : I→ℕ) (n a b : ℝ) (u : J→ℝ)
    (ha : 0≤a) (hb : 0<b) (hab : a≤b) (q : ℕ) :
    (q:ℝ)*raw P C μ g v cal k n a u ≤ taggedSum P C μ g v cal k n b q+
      (q:ℝ)*Real.log (5^(Fintype.card J):ℕ) := by
  let X := translatedPrefixCenter P C v n 0 (k:=k)
  let p := stoppedPrefixWeight μ g k cal
  let Z (i : Fin q) := fun w=>shiftLabel q i (fun j=>b*X w j)
  let c := Real.log (5^(Fintype.card J):ℕ)
  have h (i : Fin q) : raw P C μ g v cal k n a u ≤ H p (fun w=>(countCode cal w,Z i w))+c := by
    have h₁ := grid_comparison p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k cal)
      X u (fun _=>(i.val:ℝ)/q) a b ha hb hab
    have h₂ := (H_pair_extra p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k cal) (Z i) (countCode cal)).1
    exact h₁.trans (add_le_add h₂ le_rfl)
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>h i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib] using H

theorem tagged_le_raw_with_type (v : State I) (cal : Flat V) (k : I→ℕ) (n a : ℝ) (u : J→ℝ) (ha : 0<a) (q : ℕ) :
    taggedSum P C μ g v cal k n a q ≤ (q:ℝ)*(raw P C μ g v cal k n a u+
      Real.log (5^(Fintype.card J):ℕ)+Real.log (Fintype.card (CountCode V m k))) := by
  let X := translatedPrefixCenter P C v n 0 (k:=k)
  let p := stoppedPrefixWeight μ g k cal
  let Z (i : Fin q) := fun w=>shiftLabel q i (fun j=>a*X w j)
  have h (i : Fin q) : H p (fun w=>(countCode cal w,Z i w)) ≤ raw P C μ g v cal k n a u + Real.log (5^(Fintype.card J):ℕ) + Real.log (Fintype.card (CountCode V m k)) := by
    have h₁ := (H_pair_extra p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k cal) (Z i) (countCode cal)).2
    have h₂ := grid_comparison p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k cal)
      X (fun _=>(i.val:ℝ)/q) u a a ha.le ha le_rfl
    exact h₁.trans (add_le_add h₂ (le_refl (Real.log (Fintype.card (CountCode V m k)))))
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>h i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using H

end MultiplicativeConvolutions.TaggedEndpointLists
