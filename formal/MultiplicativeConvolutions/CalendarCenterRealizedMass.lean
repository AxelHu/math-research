import MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
import MultiplicativeConvolutions.CalendarCenterFinitePrefix
import MultiplicativeConvolutions.CalendarBlockCenterEntropy
import MultiplicativeConvolutions.ActualFiniteInformationMeasurable
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! Joint measurability and the mean lower bound for the finite
stopped-center entropy of the original revealed clock block. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarCenterRealizedMass

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarCenterFinitePrefix
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)


def realizedCenterLabelAt (t : ℝ) (k : I→ℕ) (q : State I×Letters m) :
    GridWord J (radius B t) :=
  centerLabel P C B t q.1 k (pre k q.2)

omit [Fintype J] in
theorem measurable_centerLabelAt (t : ℝ) (k : I→ℕ) :
    Measurable (realizedCenterLabelAt P C B t k) := by
  have hC : Measurable (fun q : State I×Letters m=>centerFromWord C q.1 (pre (X:=fun i=>Fin (m i)) k q.2)) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_of_countable (fun w : Prefix k (fun i=>Fin (m i))=>
        wordMap (C i).S (k i) (extendCutWord w i) (C i).center-(C i).center)).comp
        ((measurable_pre (X:=fun i=>Fin (m i)) k).comp measurable_snd))
  exact (measurable_floorWord _).comp <| measurable_pi_lambda _ fun j=>
    measurable_const.mul ((measurable_pi_apply j).comp ((measurable_matrixRead P).comp hC))

def centerCalendarLabel (t : ℝ) (c₀ : State I) (cal : Flat V) (x : Letters m) :
    GridWord J (radius B t) :=
  realizedCenterLabelAt P C B t (calCut e hδ hE t (fun i=>(c₀ i).1) cal) (c₀,x)

def centerCalendarMass (t : ℝ) (c₀ : State I) (cal : Flat V) (a : GridWord J (radius B t)) : ℝ :=
  obsWeight (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal)
    (centerCalendarLabel P C B e hδ hE t c₀ cal) a

def centerSurprisal (t : ℝ) (c₀ : State I) (cal : Flat V) (x : Letters m) : ℝ :=
  -Real.log (centerCalendarMass P C B μ g e hδ hE t c₀ cal
    (centerCalendarLabel P C B e hδ hE t c₀ cal x))

set_option maxHeartbeats 1000000 in
theorem measurable_centerCalendarMass (t : ℝ) (a : GridWord J (radius B t)) :
    Measurable (fun q : State I×Flat V=>centerCalendarMass P C B μ g e hδ hE t q.1 q.2 a) := by
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let hcut (q : State I×Flat V) := calCut e hδ hE t (fun i=>(q.1 i).1) q.2
  let G (k : I→ℕ) (q : State I×Flat V) :=
    obsWeight (κ q.2) (fun x=>realizedCenterLabelAt P C B t k (q.1,x)) a
  have hg (k : I→ℕ) : Measurable (G k) := measurable_conditional_obsWeight κ _ (measurable_centerLabelAt P C B t k) a
  have hm : Measurable hcut := measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) t
  change Measurable (fun q : State I×Flat V=>G (hcut q) q)
  intro U hU
  have he : (fun q : State I×Flat V=>G (hcut q) q) ⁻¹' U =
      ⋃ k : I→ℕ,(hcut ⁻¹' {k})∩(G k ⁻¹' U) := by
    ext q
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro h
      exact ⟨hcut q,rfl,h⟩
    · rintro ⟨k,h,hz⟩
      simpa only [h] using hz
  rw [he]
  exact MeasurableSet.iUnion (fun k=>(hm (measurableSet_singleton k)).inter (hg k hU))

theorem measurable_of_countable_index {X T Y : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] [MeasurableSpace Y]
    {k : X→T} (hk : Measurable k) (F : T→X→Y) (hF : ∀ a,Measurable (F a)) :
    Measurable (fun x=>F (k x) x) := by
  intro U hU
  have H : (fun x=>F (k x) x) ⁻¹' U=⋃ a,(k ⁻¹' {a})∩(F a ⁻¹' U) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    exact ⟨fun h=>⟨k x,rfl,h⟩,by rintro ⟨a,h,hz⟩; simpa only [h] using hz⟩
  exact H ▸ MeasurableSet.iUnion (fun a=>(hk (measurableSet_singleton a)).inter (hF a hU))

set_option maxHeartbeats 1000000 in
omit [Fintype J] in
theorem measurable_centerCalendarLabel (t : ℝ) :
    Measurable (fun q : (State I×Flat V)×Letters m=>centerCalendarLabel P C B e hδ hE t q.1.1 q.1.2 q.2) := by
  have hc : Measurable (fun q : (State I×Flat V)×Letters m=> calCut e hδ hE t (fun i=>(q.1.1 i).1) q.1.2) :=
    (measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) t).comp measurable_fst
  exact measurable_of_countable_index hc
    (fun k (q : (State I×Flat V)×Letters m)=>realizedCenterLabelAt P C B t k (q.1.1,q.2))
    (fun k=>(measurable_centerLabelAt P C B t k).comp (measurable_fst.fst.prodMk measurable_snd))

set_option maxHeartbeats 1000000 in
theorem measurable_centerSurprisal (t : ℝ) :
    Measurable (fun q : (State I×Flat V)×Letters m=>centerSurprisal P C B μ g e hδ hE t q.1.1 q.1.2 q.2) := by
  let L (q : (State I×Flat V)×Letters m) := centerCalendarLabel P C B e hδ hE t q.1.1 q.1.2 q.2
  let w (a : GridWord J (radius B t)) (q : (State I×Flat V)×Letters m) :=
    centerCalendarMass P C B μ g e hδ hE t q.1.1 q.1.2 a
  have hL : Measurable L := measurable_centerCalendarLabel P C B e hδ hE t
  have hw (a : GridWord J (radius B t)) : Measurable (w a) :=
    (measurable_centerCalendarMass P C B μ g e hδ hE t a).comp measurable_fst
  have hm : Measurable (fun q=>w (L q) q) := measurable_of_countable_index hL w hw
  exact (Real.measurable_log.comp hm).neg

end MultiplicativeConvolutions.CalendarCenterRealizedMass
