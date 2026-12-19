import MultiplicativeConvolutions.OriginalClockBlockEntropy
import MultiplicativeConvolutions.ParametricFiniteInformation
import MultiplicativeConvolutions.DyadicFiniteInformation

/-! Joint measurability of the finite information of the original
calendar-determined stopped word and a quantized original observation,
even though the finite stopped alphabet depends on the calendar. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualFiniteInformationMeasurable

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.ParametricFiniteInformation
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {m : I→ℕ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

omit [Fintype I] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] in
theorem measurable_state_calCut (hM : ∀ i,Measurable (e i)) (t : ℝ) :
    Measurable (fun q : State I×Flat V=>calCut e hδ hE t (fun i=>(q.1 i).1) q.2) := by
  apply measurable_pi_lambda
  intro i
  have hf : Measurable (fun q : State I×Flat V=>fun n=>q.2 (i,n)) :=
    measurable_pi_lambda _ fun n=>(measurable_pi_apply (i,n)).comp measurable_snd
  have hDelay : Measurable (fun q : State I×Flat V=>t-(q.1 i).1) :=
    measurable_const.sub (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  exact measurable_find (fun q : State I×Flat V=>exists_cut (e i) hδ (hE i)
    (fun n=>q.2 (i,n)) (t-(q.1 i).1))
    (fun k=>measurableSet_le hDelay ((measurable_calendar_elapsed (hM i) k).comp hf))

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

def calFiniteInformation (t : ℝ) (F : State I×Letters m→A) (c₀ : State I) (c : Flat V) : ℝ :=
  finiteInformation (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c)
    (pre (X:=fun i=>Fin (m i)) (calCut e hδ hE t (fun i=>(c₀ i).1) c)) (fun x=>F (c₀,x))

set_option maxHeartbeats 900000 in
theorem measurable_calFiniteInformation (t : ℝ) (F : State I×Letters m→A) (hF : Measurable F) :
    Measurable (fun q : State I×Flat V=>calFiniteInformation μ g e hδ hE t F q.1 q.2) := by
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let cut (q : State I×Flat V) := calCut e hδ hE t (fun i=>(q.1 i).1) q.2
  have hcut : Measurable cut :=
    measurable_state_calCut e hδ hE (fun _=>measurable_of_countable _) t
  let fₙ (n : I→ℕ) (q : State I×Flat V) :=
    finiteInformation (κ q.2) (pre (X:=fun i=>Fin (m i)) n) (fun x=>F (q.1,x))
  have hfn (n : I→ℕ) : Measurable (fₙ n) :=
    measurable_finiteInformation κ (fun q : State I×Letters m=>pre n q.2)
      ((measurable_pre n).comp measurable_snd) F hF
  intro U hU
  have he : (fun q : State I×Flat V=>calFiniteInformation μ g e hδ hE t F q.1 q.2) ⁻¹' U =
      ⋃ n : I→ℕ,(cut ⁻¹' {n}) ∩ (fₙ n ⁻¹' U) := by
    ext q
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    change fₙ (cut q) q∈U ↔ _
    constructor
    · intro h
      exact ⟨cut q,rfl,h⟩
    · rintro ⟨n,h,hz⟩
      simpa only [h] using hz
  rw [he]
  exact MeasurableSet.iUnion (fun n=>(hcut (measurableSet_singleton n)).inter (hfn n hU))

end MultiplicativeConvolutions.ActualFiniteInformationMeasurable
