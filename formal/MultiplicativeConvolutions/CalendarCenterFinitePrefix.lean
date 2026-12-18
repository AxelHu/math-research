import MultiplicativeConvolutions.CalendarBlockCenterEntropy
import MultiplicativeConvolutions.FiniteCalendarFiberKernel

/-! The stopped-center entropy depends on the observed block calendar
prefix only, not on unrevealed future calendar letters. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarCenterFinitePrefix

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.IndependentObservationFibers
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

def centerLabel (t : ℝ) (c₀ : State I) (k : I→ℕ) (w : Prefix k (fun i=>Fin (m i))) : GridWord J (radius B t) :=
  floorWord (radius B t) (fun j=>Real.exp t*matrixRead P (centerFromWord C c₀ w) j)

def prefixPosterior (k : I→ℕ) (c : Flat V) : Measure (Prefix k (fun i=>Fin (m i))) :=
  Measure.infinitePi (fun p : Σ i,Fin (k i)=>atomKernel (μ p.1) (g p.1) (c (p.1,p.2.val)))

set_option maxHeartbeats 1200000 in
theorem centerCalEntropy_eq_prefix (t : ℝ) (c₀ : State I) (c : Flat V) :
    let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
    centerCalEntropy P C B μ g e hδ hE t c₀ c=
      obsEntropy (prefixPosterior μ g k c) (centerLabel P C B t c₀ k) := by
  intro k
  let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let R := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) (rest k c)
  let U := prefixPosterior μ g k c
  let w := pre (X:=fun i=>Fin (m i)) k
  have hSplit : Q.map (fun x=>(w x,rest k x))=U.prod R :=
    dependent_stopped_posterior_split μ g (calCut e hδ hE t (fun i=>(c₀ i).1)) c
  have hm : Q.map w=U := by
    have hEq : Prod.fst ∘ (fun x=>(w x,rest k x))=w := rfl
    rw [←hEq,←Measure.map_map measurable_fst ((measurable_pre k).prodMk (measurable_rest k)),hSplit,
      Measure.map_fst_prod,measure_univ,one_smul]
  let L := centerLabel P C B t c₀ k
  have hL : Measurable L := measurable_of_countable _
  change obsEntropy Q (L ∘ w)=obsEntropy U L
  unfold obsEntropy
  congr 1
  funext a
  unfold obsWeight
  rw [←hm,Measure.map_apply (measurable_pre k) (hL (measurableSet_singleton a))]
  rfl

theorem centerCalEntropy_depends_only_prefix (t : ℝ) (c₀ : State I) (c c' : Flat V)
    (hEq : ∀ i j,j<calCut e hδ hE t (fun i=>(c₀ i).1) c i→c (i,j)=c' (i,j)) :
    centerCalEntropy P C B μ g e hδ hE t c₀ c=centerCalEntropy P C B μ g e hδ hE t c₀ c' := by
  have hk : calCut e hδ hE t (fun i=>(c₀ i).1) c'=
      calCut e hδ hE t (fun i=>(c₀ i).1) c := by
    funext i
    exact firstCut_prefix_invariant (e i) hδ (hE i) _ (hEq i)
  have hP : prefixPosterior μ g (calCut e hδ hE t (fun i=>(c₀ i).1) c) c =
      prefixPosterior μ g (calCut e hδ hE t (fun i=>(c₀ i).1) c) c' := by
    unfold prefixPosterior
    congr 1
    funext p
    rw [hEq p.1 p.2.val p.2.isLt]
  calc
    _ = obsEntropy (prefixPosterior μ g (calCut e hδ hE t (fun i=>(c₀ i).1) c) c)
      (centerLabel P C B t c₀ (calCut e hδ hE t (fun i=>(c₀ i).1) c)) :=
      centerCalEntropy_eq_prefix P C B μ g e hδ hE t c₀ c
    _ = obsEntropy (prefixPosterior μ g (calCut e hδ hE t (fun i=>(c₀ i).1) c') c')
      (centerLabel P C B t c₀ (calCut e hδ hE t (fun i=>(c₀ i).1) c')) := by rw [hk,hP]
    _ = _ := (centerCalEntropy_eq_prefix P C B μ g e hδ hE t c₀ c').symm

end MultiplicativeConvolutions.CalendarCenterFinitePrefix
