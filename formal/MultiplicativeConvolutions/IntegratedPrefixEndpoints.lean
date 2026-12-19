import MultiplicativeConvolutions.RawPrefixReadout
import MultiplicativeConvolutions.DisclosureBudget
import MultiplicativeConvolutions.AveragedTaggedIncrement

/-! Arbitrary (also random or state-dependent) shifts can be used at
the two endpoints; the letter-count disclosure is paid only once. -/
noncomputable section
namespace MultiplicativeConvolutions.IntegratedPrefixEndpoints
open Set MeasureTheory Filter
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
open MultiplicativeConvolutions.OriginalTaggedReportMean
open MultiplicativeConvolutions.TaggedEndpointLists
open MultiplicativeConvolutions.RawPrefixReadout
open MultiplicativeConvolutions.DisclosureBudget
open MultiplicativeConvolutions.AveragedTaggedIncrement
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.CalendarInformationBounds
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
  {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
  (F : Ω→State I×Flat V) (hF : Measurable F) (hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1)

def rawMean (n a : ℝ) (u : Ω→J→ℝ) : ℝ := ∫ x,rawAt P C μ g e hδ hE n a (F x) (u x) ∂Q

include hF hPos in
theorem raw_integrable (n a : ℝ) (u : Ω→J→ℝ) (hu : Measurable u) :
    Integrable (fun x=>rawAt P C μ g e hδ hE n a (F x) (u x)) Q :=
  Integrable.of_bound ((measurable_rawAt P C μ g e hδ hE n a).comp (hF.prodMk hu)).aestronglyMeasurable
    (wordBudget m δ n) (hPos.mono fun x hx=>by
      have h := rawAt_band P C μ g e hδ hE n a (F x) (u x) hx
      rw [Real.norm_of_nonneg h.1];exact h.2)

include hF hPos in
theorem tagged_integrable (n a : ℝ) (q : ℕ) :
    Integrable (fun x=>taggedAt P C μ g e hδ hE n a q (F x)) Q :=
  Integrable.of_bound ((measurable_taggedAt P C μ g e hδ hE n a q).comp hF).aestronglyMeasurable
    ((q:ℝ)*wordBudget m δ n) (hPos.mono fun x hx=>by
      have h := taggedAt_band P C μ g e hδ hE n a q (F x) hx
      rw [Real.norm_of_nonneg h.1];exact h.2)

include hF hPos in
theorem integrated_fine_endpoint (n a b : ℝ) (ha : 0≤a) (hb : 0<b) (hab : a≤b)
    (q : ℕ) (u : Ω→J→ℝ) (hu : Measurable u) :
    (q:ℝ)*rawMean P C μ g e hδ hE Q F n a u≤meanTagged P C μ g e hδ hE Q F n b q+
      (q:ℝ)*Real.log (5^(Fintype.card J):ℕ) := by
  let R (x : Ω) := rawAt P C μ g e hδ hE n a (F x) (u x)
  let T (x : Ω) := taggedAt P C μ g e hδ hE n b q (F x)
  let c := (q:ℝ)*Real.log (5^(Fintype.card J):ℕ)
  have hR : Integrable R Q := raw_integrable P C μ g e hδ hE Q F hF hPos n a u hu
  have hT : Integrable T Q := tagged_integrable P C μ g e hδ hE Q F hF hPos n b q
  have hi := integral_mono (hR.const_mul (q:ℝ)) (hT.add (integrable_const c))
    (fun x=>raw_le_fine_tagged P C μ g (F x).1 (F x).2
      (calCut e hδ hE n (fun i=>((F x).1 i).1) (F x).2) n a b (u x) ha hb hab q)
  change (∫ x,(q:ℝ)*R x ∂Q)≤∫ x,T x+c ∂Q at hi
  rw [integral_const_mul (q:ℝ) R,integral_add hT (integrable_const c),integral_const c] at hi
  simpa only [probReal_univ,one_smul] using hi

include hF hPos in
theorem integrated_coarse_endpoint (n a : ℝ) (hn : 0≤n) (ha : 0<a)
    (q : ℕ) (u : Ω→J→ℝ) (hu : Measurable u) :
    meanTagged P C μ g e hδ hE Q F n a q ≤
      (q:ℝ)*(rawMean P C μ g e hδ hE Q F n a u+
        Real.log (5^(Fintype.card J):ℕ)+typeBudget V m δ n) := by
  let R (x : Ω) := rawAt P C μ g e hδ hE n a (F x) (u x)
  let T (x : Ω) := taggedAt P C μ g e hδ hE n a q (F x)
  let c := Real.log (5^(Fintype.card J):ℕ)+typeBudget V m δ n
  have hR : Integrable R Q := raw_integrable P C μ g e hδ hE Q F hF hPos n a u hu
  have hT : Integrable T Q := tagged_integrable P C μ g e hδ hE Q F hF hPos n a q
  have hRc : Integrable (fun x=>R x+c) Q := hR.add (integrable_const c)
  have hE' : ∀ᵐ x ∂Q,T x≤(q:ℝ)*(R x+c) := hPos.mono fun x hx=>by
    let k := calCut e hδ hE n (fun i=>((F x).1 i).1) (F x).2
    have h := tagged_le_raw_with_type P C μ g (F x).1 (F x).2 k n a (u x) ha q
    have hK := physical_type_cost (m:=m) e hδ hE n hn (F x) hx
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change R x+Real.log (5^(Fintype.card J):ℕ)+_≤R x+_
    dsimp only [c]
    linarith only [hK]
  have hi := integral_mono_ae hT (hRc.const_mul (q:ℝ)) hE'
  change (∫ x,T x ∂Q)≤∫ x,(q:ℝ)*(R x+c) ∂Q at hi
  rw [integral_const_mul,integral_add hR (integrable_const c),integral_const c] at hi
  simpa only [probReal_univ,one_smul,c,add_assoc] using hi

end MultiplicativeConvolutions.IntegratedPrefixEndpoints
