import ConditionalPowers.ClockActualWordProbability
import ConditionalPowers.ClockCodes
import ConditionalPowers.ClockHaarStationary
import Mathlib.Tactic

/-! The transition measure of the genuine process is the disjoint
sum of the same bounded chronological branches used by Haar
stationarity. A code with impossible source delays has weight zero. -/
noncomputable section
namespace ConditionalPowers.ClockActualTransport
open MeasureTheory Measure Set Finset
open OrdinaryStop ClockFreshTail ClockPositiveSupport ClockActualWordProbability
open ProductClockEquilibrium ClockCodes ClockReachable JointClockSemigroup ClockHaarMass
open ClockHaarStationary ClockDensityNormalization RealClockStationary ReverseClockWords
open scoped ENNReal
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)]
variable [MeasurableSpace (Joint G)] [MeasurableSingletonClass (Joint G)]

omit [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] in
theorem inputCylinder_measurable (w : ∀ i,List (A i)) :
    MeasurableSet (inputCylinder w) := by
  have H : inputCylinder w=⋂ i,⋂ k : Fin (w i).length,
      (fun z : Addr A=>z (i,k)) ⁻¹' {(w i).get k} := by
    ext z
    simp only [inputCylinder,mem_setOf_eq,mem_iInter,Set.mem_preimage,mem_singleton_iff]
  rw [H]
  exact MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun k=>
    (measurable_pi_apply (i,(k:ℕ))) (measurableSet_singleton _)))

omit [MeasurableSingletonClass (Joint G)] in
theorem actualLaw_bounded_word_sum
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    (a : ∀ i,A i) (t : ℝ) (x : Joint G) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),t-delay x i≤elapsed (d i) z (N i))
    (V : Set (Joint G)) (hV : MeasurableSet V) :
    actualLaw p d hd U a t x V=
      ∑ w : ∀ i,ClockWords (A i) (N i),
        if x*element d U t (fun i=>(decode (w i)).reverse)∈V then
          branchMass p d (delay x) t (fun i=>decode (w i)) else 0 := by
  classical
  let C := ∀ i,ClockWords (A i) (N i)
  let L (w : C) (i : I) := decode (w i)
  let E (w : C) := x*element d U t (fun i=>(L w i).reverse)
  let F (z : Addr A) (i : I) :=
    (decodeWord (readClock d (fun i=>t-delay x i) N hN a z i)).reverse
  let M (w : C) := F ⁻¹' {L w}
  let B : Finset C := Finset.univ.filter fun w=>E w∈V
  let μ := infinitePi (fun q : I×ℕ=>p q.1)
  have hL : Function.Injective L := by
    intro y z h
    exact funext (fun i=>decode_injective (N i) (congrFun h i))
  have hMeas (w : C) : MeasurableSet (M w) := by
    dsimp only [M,F]
    rw [read_reversed_fibre d (fun i j=>(hd i j).le)]
    split
    · exact inputCylinder_measurable _
    · exact MeasurableSet.empty
  have e (z : Addr A) (w : C) (hz : z∈M w) :
      endpoint d U x t N hN a z=E w := by
    change F z=L w at hz
    have h (i : I) : decodeWord (readClock d (fun i=>t-delay x i) N hN a z i)=(L w i).reverse := by
      simpa only [F,List.reverse_reverse] using congrArg List.reverse (congrFun hz i)
    simp only [endpoint,E,h]
  have hAll : (endpoint d U x t N hN a) ⁻¹' V=⋃ w∈B,M w := by
    ext z
    constructor
    · intro hz
      have hEx (i : I) : ∃ w : ClockWords (A i) (N i),decode w=F z i := by
        apply decode_surj_bounded
        simp only [F,List.length_reverse,decode_readClock,List.length_ofFn]
        exact cutIndex_le _ _ _ _ _
      choose w hw using hEx
      have hz' : z∈M w := by
        change F z=L w
        exact funext (fun i=>(hw i).symm)
      have hE : E w∈V := e z w hz' ▸ hz
      exact mem_iUnion₂.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE⟩,hz'⟩
    · intro hz
      obtain ⟨w,hw,hz⟩ := mem_iUnion₂.mp hz
      change endpoint d U x t N hN a z ∈ V
      rw [e z w hz]
      exact (Finset.mem_filter.mp hw).2
  have hDis : Set.PairwiseDisjoint (↑B : Set C) M := by
    intro v _ w _ hne
    refine Set.disjoint_left.mpr (fun z hv hw=>hne (hL ?_))
    exact (show F z=L v from hv).symm.trans (show F z=L w from hw)
  rw [actualLaw,Measure.map_apply (endpoint_measurable d U x t _ _ a) hV]
  change μ ((endpoint d U x t _ _ a) ⁻¹' V)=_
  rw [show endpoint d U x t _ (cutoff_spec d hd (fun i=>t-delay x i)) a=
    endpoint d U x t N hN a from funext (fun z=>endpoint_eq_of_bounds d U x t _ _
      (cutoff_spec d hd (fun i=>t-delay x i)) hN a z),hAll,
    measure_biUnion_finset hDis (fun w _=>hMeas w)]
  change ∑ w∈B,μ (M w)=_
  rw [show B=Finset.univ.filter (fun w=>E w∈V) from rfl,Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _=>?_
  have hh : μ (M w)=branchMass p d (delay x) t (L w) :=
    read_reversed_fibre_mass p d (fun i j=>(hd i j).le) (delay x) t N hN a (L w)
  rw [hh]

#print axioms actualLaw_bounded_word_sum
end ConditionalPowers.ClockActualTransport
