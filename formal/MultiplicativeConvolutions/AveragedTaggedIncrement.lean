import MultiplicativeConvolutions.OriginalTaggedReportMean
import MultiplicativeConvolutions.UniformAnnulusCover

/-! Average the genuine one-step entropy inequality over the initial
state and calendar. All terms are measurable and bounded on physical
states, irrespective of the arbitrary representatives used in the proof. -/
noncomputable section
namespace MultiplicativeConvolutions.AveragedTaggedIncrement
open MeasureTheory Set
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
open MultiplicativeConvolutions.OriginalTaggedReportMean
open MultiplicativeConvolutions.CalendarInformationBounds
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
omit [Fintype J] in
theorem cover_band (k : I→ℕ) (n d M : ℝ) (z : State I×Flat V) :
    0≤originalCoverAt P C μ g n d M k z ∧ originalCoverAt P C μ g n d M k z≤1 := by
  unfold originalCoverAt
  refine ⟨Finset.sum_nonneg (fun w _=>?_),(Finset.sum_le_sum (g:=fun w=>stoppedPrefixWeight μ g k z.2 w)
    (fun w _=>?_)).trans_eq (stoppedPrefixWeight_sum μ g k z.2)⟩
  · split <;> first | exact le_rfl | exact ENNReal.toReal_nonneg
  · split <;> first | exact le_rfl | exact ENNReal.toReal_nonneg

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
  (F : Ω→State I×Flat V) (hF : Measurable F) (hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1)

def meanTagged (n a : ℝ) (q : ℕ) : ℝ :=
  ∫ x,taggedAt P C μ g e hδ hE n a q (F x) ∂Q

include hF hPos in
theorem original_mean_increment (n d a : ℝ) (hd : 0<d) (ha : 0<a)
    (q : ℕ) (hq : Odd q) (hSmall : 4*d<1/(q:ℝ)) (r : ℝ) (hr : 0<r) (hr' : r<1) :
    meanTagged P C μ g e hδ hE Q F n (2*a) q-meanTagged P C μ g e hδ hE Q F n a q ≤
      (q:ℝ)*(-Real.log (1-r))+
      ((q:ℝ)*(∫ x,originalCover P C μ g e hδ hE n (d/a) (1/a) (F x) ∂Q)+Fintype.card J)*
      ((Fintype.card J:ℝ)*Real.log 2-Real.log r) := by
  let U (a : ℝ) := taggedAt P C μ g e hδ hE n a q ∘ F
  let V₀ := originalCover P C μ g e hδ hE n (d/a) (1/a) ∘ F
  let D := (Fintype.card J:ℝ)*Real.log 2-Real.log r
  let b := (q:ℝ)*(-Real.log (1-r))
  have hU (a : ℝ) : Integrable (U a) Q := Integrable.of_bound
    ((measurable_taggedAt P C μ g e hδ hE n a q).comp hF).aestronglyMeasurable ((q:ℝ)*wordBudget m δ n)
    (hPos.mono fun x hx=>by
      have h := taggedAt_band P C μ g e hδ hE n a q (F x) hx
      rw [Real.norm_of_nonneg (show 0≤U a x from h.1)]; exact h.2)
  have hV : Integrable V₀ Q := Integrable.of_bound
    ((measurable_originalCover P C μ g e hδ hE n _ _).comp hF).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x=>by
      have h := cover_band P C μ g (calCut e hδ hE n (fun i=>((F x).1 i).1) (F x).2) n (d/a) (1/a) (F x)
      rw [Real.norm_of_nonneg (show 0≤V₀ x from h.1)]; exact h.2)
  have hVC : Integrable (fun x=>(q:ℝ)*V₀ x+(Fintype.card J:ℝ)) Q := (hV.const_mul (q:ℝ)).add (integrable_const (Fintype.card J:ℝ))
  have hVD : Integrable (fun x=>((q:ℝ)*V₀ x+(Fintype.card J:ℝ))*D) Q := hVC.mul_const D
  have hi := integral_mono ((hU (2*a)).sub (hU a)) ((integrable_const b).add hVD)
    (fun x=>original_successive_bit_increment P C μ g (F x).1 (F x).2
      (calCut e hδ hE n (fun i=>((F x).1 i).1) (F x).2) n d a hd ha q hq hSmall r hr hr')
  change (∫ x,U (2*a) x-U a x ∂Q) ≤ (∫ x,b+((q:ℝ)*V₀ x+(Fintype.card J:ℝ))*D ∂Q) at hi
  rw [integral_sub (hU (2*a)) (hU a),integral_add (integrable_const b) hVD,
    integral_mul_const D (fun x=>(q:ℝ)*V₀ x+(Fintype.card J:ℝ)),integral_add (hV.const_mul (q:ℝ)) (integrable_const (Fintype.card J:ℝ)),
    integral_const_mul (q:ℝ) V₀,integral_const b,integral_const (Fintype.card J:ℝ)] at hi
  simpa only [probReal_univ,one_smul] using hi

end MultiplicativeConvolutions.AveragedTaggedIncrement
