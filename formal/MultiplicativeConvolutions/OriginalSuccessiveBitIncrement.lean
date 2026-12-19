import MultiplicativeConvolutions.ActualTaggedChildEntropy

/-! Single-step entropy inequality for the original stopped-word law.
Only the actual annulus cover depends on the calendar and initial state. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
open MeasureTheory Set
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ActualTaggedChildEntropy
open MultiplicativeConvolutions.DyadicShiftPermutation
open MultiplicativeConvolutions.ExchangeShiftGeometry
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.UncoveredGridPrediction
open MultiplicativeConvolutions.SuccessiveBitMistakes
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

def taggedSum (v : State I) (cal : Flat V) (k : I→ℕ) (n a : ℝ) (q : ℕ) : ℝ :=
  ∑ i : Fin q,H (stoppedPrefixWeight μ g k cal) (fun w=>(countCode cal w,
    shiftLabel q i (fun j=>a*translatedPrefixCenter P C v n 0 w j)))

set_option maxHeartbeats 1400000 in
theorem original_successive_bit_increment (v : State I) (cal : Flat V) (k : I→ℕ) (n d a : ℝ)
    (hd : 0<d) (ha : 0<a) (q : ℕ) (hq : Odd q) (hSmall : 4*d<1/(q:ℝ)) (r : ℝ)
    (hr : 0<r) (hr' : r<1) :
    taggedSum P C μ g v cal k n (2*a) q-taggedSum P C μ g v cal k n a q ≤
      (q:ℝ)*(-Real.log (1-r))+
      ((q:ℝ)*originalCoverAt P C μ g n (d/a) (1/a) k (v,cal)+Fintype.card J)*
      ((Fintype.card J:ℝ)*Real.log 2-Real.log r) := by
  let X := translatedPrefixCenter P C v n 0 (k:=k)
  let p := stoppedPrefixWeight μ g k cal
  let f := matchedPermutation P C μ g n (d/a) (1/a) k v cal
  let ok := fun w=>f w=w ∧ 0<p w
  let D := doubleShift q hq
  let cell (i : Fin q) (z : ℝ) := fun w=>shiftLabel q i (fun j=>z*X w j)
  let tag (i : Fin q) := fun w=>(countCode cal w,cell i a w)
  let child (i : Fin q) := cell i (2*a)
  let pred (i : Fin q) := rep (tag (D.symm i)) ok
  let err (i : Fin q) := ∑ w,if child i w≠child i (pred i (tag (D.symm i) w)) then p w else 0
  let cost := (Fintype.card J:ℝ)*Real.log 2-Real.log r
  have hE : (∑ i,err i) ≤ (q:ℝ)*originalCoverAt P C μ g n (d/a) (1/a) k (v,cal)+Fintype.card J :=
    original_mistake_mass P C μ g v cal k n d a hd ha q hq hSmall
  have hC : 0≤cost := sub_nonneg.mpr ((Real.log_nonpos hr.le hr'.le).trans
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))))
  have hs (i : Fin q) : H p (fun w=>(countCode cal w,child i w))-H p (tag (D.symm i))≤
      -Real.log (1-r)+err i*cost := by
    have h := tagged_child_entropy p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k cal)
      (countCode cal) (fun w j=>a*X w j) q hq (D.symm i) r hr hr' (pred i)
    simpa only [←mul_assoc,show doubleShift q hq (D.symm i)=i from D.apply_symm_apply i] using h
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hs i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.sum_mul] at hsum
  have hPerm : (∑ i,H p (tag (D.symm i)))=∑ i,H p (tag i) := D.symm.sum_comp (fun i=>H p (tag i))
  rw [hPerm] at hsum
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hE hC))

end MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
