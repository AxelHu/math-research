import ConditionalPowers.ClockReachable
import ConditionalPowers.ProductClockStop
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

/-! Every attained shortest-stop word has positive mass under the
original independent address law with positive one-letter weights.
Reading a prescribed tuple is a finite-cylinder event. -/
noncomputable section
namespace ConditionalPowers.ClockPositiveSupport
open MeasureTheory Measure Set Filter Topology
open OrdinaryStop ProductClockStop ClockReachable ClockReturnWords JointClockSemigroup
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A G : I→Type*} [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]

def readClock (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),s i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (z : ∀ q : I×ℕ,A q.1) (i : I) : Word (A i) (N i) :=
  stoppedWord (d i) (s i) (N i) (hN i) (pad i) (fun k=>z ⟨i,k⟩)

def decodeWord {X : Type*} {N : ℕ} (w : Word X N) : List X :=
  List.ofFn (fun j : Fin w.1.val=>w.2 ⟨j,by have H := w.1.isLt; omega⟩)

omit [Fintype I] [DecidableEq I] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem decode_readClock (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),s i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (z : ∀ q : I×ℕ,A q.1) (i : I) :
    decodeWord (readClock d s N hN pad z i) =
      List.ofFn (fun j : Fin (cutIndex (d i) (s i) (N i) (hN i) (fun k=>z (i,k)))=>z (i,j)) := by
  unfold decodeWord readClock
  congr 1
  funext j
  have hj : (j:ℕ)<cutIndex (d i) (s i) (N i) (hN i) (fun k=>z (i,k)) := j.isLt
  simp only [stoppedWord,if_pos hj]

omit [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem readClock_fiber (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),s i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (z : ∀ q : I×ℕ,A q.1) :
    (fun y i=>readClock d s N hN pad y i) ⁻¹' {fun i=>readClock d s N hN pad z i} =
      (prefixCoords (fun i=>(readClock d s N hN pad z i).1.val):Set (I×ℕ)).pi
        (fun q=>{z q}) := by
  ext y
  have hEq (i : I) :
      readClock d s N hN pad y i=readClock d s N hN pad z i ↔
      ∀ k : Fin ((readClock d s N hN pad z i).1.val),y (i,k)=z (i,k) := by
    have E := congrArg ((fun k=>y (i,k))∈·)
      (stop_fiber (d i) (s i) (N i) (hN i) (pad i) (fun k=>z (i,k)))
    exact Iff.of_eq E
  change ((fun i=>readClock d s N hN pad y i)=(fun i=>readClock d s N hN pad z i)) ↔ _
  constructor
  · intro h q hq
    rcases q with ⟨i,k⟩
    have hk := (prefixCoords_mem _ _ _).mp hq
    exact (hEq i).mp (congrFun h i) ⟨k,hk⟩
  · intro h
    funext i
    exact (hEq i).mpr (fun k=>h (i,k) ((prefixCoords_mem _ _ _).mpr k.isLt))

theorem readClock_fiber_pos (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hpos : ∀ i a,0<p i {a}) (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),s i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (z : ∀ q : I×ℕ,A q.1) :
    0 < infinitePi (fun q : I×ℕ=>p q.1)
      ((fun y i=>readClock d s N hN pad y i) ⁻¹' {fun i=>readClock d s N hN pad z i}) := by
  rw [readClock_fiber,Measure.infinitePi_pi _ (fun _ _=>measurableSet_singleton _)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun q _=>(hpos q.1 (z q)).ne') )

variable [∀ i,Fintype (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

def endpoint (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (x : Joint G) (t : ℝ)
    (N : I→ℕ) (hN : ∀ i (z : ℕ→A i),t-delay x i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (z : ∀ q : I×ℕ,A q.1) : Joint G :=
  x * element d U t (fun i=>decodeWord (readClock d (fun i=>t-delay x i) N hN pad z i))

omit [DecidableEq I] [∀ i,TopologicalSpace (G i)] [BorelSpace (Joint G)] in
theorem endpoint_measurable (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (x : Joint G) (t : ℝ)
    (N : I→ℕ) (hN : ∀ i (z : ℕ→A i),t-delay x i≤elapsed (d i) z (N i)) (pad : ∀ i,A i) :
    Measurable (endpoint d U x t N hN pad) := by
  let R := fun z i=>readClock d (fun i=>t-delay x i) N hN pad z i
  have hR : Measurable R :=
    measurable_pi_lambda _ (fun i=>
      (stop_measurable (d i) (t-delay x i) (N i) (hN i) (pad i)).comp
        (measurable_pi_lambda _ fun k=>measurable_pi_apply (i,k)))
  let f (w : ∀ i,Word (A i) (N i)) : Joint G := x*element d U t (fun i=>decodeWord (w i))
  exact (measurable_of_countable f).comp hR

theorem endpoint_mem_support (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hpos : ∀ i a,0<p i {a}) (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (x : Joint G) (t : ℝ)
    (N : I→ℕ) (hN : ∀ i (z : ℕ→A i),t-delay x i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (z : ∀ q : I×ℕ,A q.1) :
    endpoint d U x t N hN pad z ∈
      ((infinitePi (fun q : I×ℕ=>p q.1)).map (endpoint d U x t N hN pad)).support := by
  let μ := infinitePi (fun q : I×ℕ=>p q.1)
  let E := endpoint d U x t N hN pad
  let R := fun y i=>readClock d (fun i=>t-delay x i) N hN pad y i
  rw [(nhds_basis_opens _).mem_measureSupport]
  intro V ⟨hz,hV⟩
  change 0<(μ.map E) V
  rw [Measure.map_apply (endpoint_measurable d U x t N hN pad) hV.measurableSet]
  have hsub : R ⁻¹' {R z} ⊆ E ⁻¹' V := by
    intro y hy
    change R y=R z at hy
    have e : E y=E z := congrArg (fun w : ∀ i,Word (A i) (N i)=>
      x*element d U t (fun i=>decodeWord (w i))) hy
    change E y∈V
    rwa [e]
  exact (readClock_fiber_pos p hpos d (fun i=>t-delay x i) N hN pad z).trans_le (measure_mono hsub)


omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
    [∀ i,MeasurableSingletonClass (A i)] [∀ i,TopologicalSpace (G i)] [MeasurableSpace (Joint G)]
    [BorelSpace (Joint G)] in
theorem endpoint_eq_of_bounds (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (x : Joint G) (t : ℝ)
    (N M : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),t-delay x i≤elapsed (d i) z (N i))
    (hM : ∀ i (z : ℕ→A i),t-delay x i≤elapsed (d i) z (M i))
    (pad : ∀ i,A i) (z : ∀ q : I×ℕ,A q.1) :
    endpoint d U x t N hN pad z=endpoint d U x t M hM pad z := rfl

section Actual
variable [∀ i,Nonempty (A i)] [∀ i,DecidableEq (A i)] [∀ i,IsTopologicalGroup (G i)]
variable [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]

def cutoff (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (s : I→ℝ) (i : I) : ℕ :=
  (finite_duration_uniform_cut (d i) (hd i) (s i)).choose

omit [Fintype I] [DecidableEq I] [∀ i,MeasurableSpace (A i)]
    [∀ i,MeasurableSingletonClass (A i)] [∀ i,DecidableEq (A i)] in
theorem cutoff_spec (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (s : I→ℝ) :
    ∀ i (z : ℕ→A i),s i≤elapsed (d i) z (cutoff d hd s i) :=
  fun i=>(finite_duration_uniform_cut (d i) (hd i) (s i)).choose_spec

def actualLaw (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    (pad : ∀ i,A i) (t : ℝ) (x : Joint G) : Measure (Joint G) :=
  (infinitePi (fun q : I×ℕ=>p q.1)).map
    (endpoint d U x t _ (cutoff_spec d hd (fun i=>t-delay x i)) pad)

instance actualLaw_isProbability (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    (pad : ∀ i,A i) (t : ℝ) (x : Joint G) : IsProbabilityMeasure (actualLaw p d hd U pad t x) :=
  isProbabilityMeasure_map (endpoint_measurable d U x t _ (cutoff_spec d hd _) pad).aemeasurable

omit [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)] in
theorem attainable_subset_positive_support (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hpos : ∀ i a,0<p i {a}) (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a)
    (U : ∀ i,A i→G i) (pad : ∀ i,A i) (x : Joint G) (n : ℕ) :
    attainable d U pad x n ⊆ ⋃ t : Set.Ici (0:ℝ),(actualLaw p d hd U pad t x).support := by
  rintro q ⟨t,ht,w,_,rfl,h⟩
  let z (q : I×ℕ) : A q.1 := prefixCode (pad q.1) (w q.1) q.2
  have ht' : 0≤t := (Nat.cast_nonneg (α:=ℝ) n).trans ht
  apply Set.mem_iUnion.mpr
  refine ⟨⟨t,ht'⟩,?_⟩
  let N := cutoff d hd (fun i=>t-delay x i)
  let H := cutoff_spec d hd (fun i=>t-delay x i)
  have E : endpoint d U x t N H pad z = x*element d U t w := by
    unfold endpoint
    congr 2
    funext i
    rw [decode_readClock]
    obtain ⟨k,hk,hz⟩ := h i
    exact hz
  change x*element d U t w ∈ (actualLaw p d hd U pad t x).support
  rw [←E]
  exact endpoint_mem_support p hpos d U x t N H pad z

/-- At every point of the closed state space and from every allowed
start, each neighborhood is hit with positive probability at some
nonnegative time. This is support density for the actual law. -/
theorem positive_transition_support_dense (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hpos : ∀ i a,0<p i {a}) (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a)
    (U : ∀ i,A i→G i) (a : ∀ i,A i) (x : Joint G)
    (hx : x∈(Subgroup.closure (generators d U)).topologicalClosure) :
    closure ((↑(Subgroup.closure (generators d U)).topologicalClosure : Set (Joint G)) ∩
      halfOpen (fun i=>d i (a i))) ⊆
      closure (⋃ t : Set.Ici (0:ℝ),(actualLaw p d hd U a t x).support) :=
  (attainable_dense_in_state_space d hd U a x hx 0).trans
    (closure_mono (attainable_subset_positive_support p hpos d hd U a x 0))

end Actual

#print axioms decode_readClock
#print axioms readClock_fiber_pos
#print axioms endpoint_measurable
#print axioms endpoint_mem_support
#print axioms endpoint_eq_of_bounds
#print axioms positive_transition_support_dense
end ConditionalPowers.ClockPositiveSupport
