import ConditionalPowers.ClockPositiveSupport
import ConditionalPowers.ClockWordGroup
import ConditionalPowers.ClockFrames
import Mathlib.Tactic

/-! The stopped law is supported on the clock state space, including
its delay endpoints. With positive letter weights the union of its
actual supports is dense in exactly that space. -/
noncomputable section
namespace ConditionalPowers.ClockStateLaw
open MeasureTheory Measure Set Filter Topology Multiplicative
open OrdinaryStop ClockComposition ClockFrames ClockReachable ClockReturnWords JointClockSemigroup
open ClockPositiveSupport ClockWordGroup
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]

def stateSpace (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i) : Set (Joint G) :=
  closure ((↑(Subgroup.closure (generators d U)).topologicalClosure : Set (Joint G)) ∩
    halfOpen (fun i=>d i (a i)))

omit [Fintype I] in
theorem state_group (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i) {x : Joint G}
    (hx : x∈stateSpace d U a) :
    x∈(Subgroup.closure (generators d U)).topologicalClosure :=
  closure_minimal inter_subset_left (Subgroup.isClosed_topologicalClosure _) hx

omit [Fintype I] in
theorem state_delay (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i) {x : Joint G}
    (hx : x∈stateSpace d U a) (i : I) :
    delay x i∈Icc 0 (d i (a i)) := by
  let Γ := (Subgroup.closure (generators d U)).topologicalClosure
  let S : Set (Joint G) := (fun x : Joint G=>delay x i) ⁻¹' Icc 0 (d i (a i))
  have hs : ((Γ:Set (Joint G)) ∩ halfOpen (fun j=>d j (a j)))⊆S :=
    fun _ h=>⟨(h.2 i).1,(h.2 i).2.le⟩
  exact closure_minimal hs (isClosed_Icc.preimage (continuous_delay i)) hx


omit [Fintype I] in
theorem state_compact [∀ i,CompactSpace (G i)]
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i) :
    IsCompact (stateSpace d U a) := by
  let B (i : I) : Set (Multiplicative ℝ × G i) :=
    (ofAdd '' Icc 0 (d i (a i))) ×ˢ univ
  apply IsCompact.of_isClosed_subset
    (s:=Set.univ.pi B) (isCompact_univ_pi (fun _=>(isCompact_Icc.image continuous_ofAdd).prod isCompact_univ))
    isClosed_closure
  intro x hx i _
  exact ⟨⟨delay x i,state_delay d U a hx i,rfl⟩,mem_univ _⟩

omit [Fintype I] in
theorem identity_in_state (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (hpos : ∀ i,0<d i (a i)) : (1:Joint G)∈stateSpace d U a := by
  apply subset_closure
  refine ⟨Subgroup.one_mem _,fun i=>?_⟩
  change (0:ℝ)∈Ico 0 (d i (a i))
  exact ⟨le_rfl,hpos i⟩

omit [Fintype I] [DecidableEq I] in
theorem wordDelay_ofFn (d : ∀ i,A i→ℝ) (z : ∀ i,ℕ→A i) (i : I) (n : ℕ) :
    wordDelay d i (List.ofFn (fun j : Fin n=>z i j))=elapsed (d i) (z i) n := by
  rw [wordDelay,List.map_ofFn,List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j=>d i (z i j)) n

theorem endpoint_stays_in_state
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (hmax : ∀ i b,d i b≤d i (a i)) {x : Joint G} (hx : x∈stateSpace d U a)
    {t : ℝ} (ht : 0≤t) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),t-delay x i≤elapsed (d i) z (N i))
    (pad : ∀ i,A i) (z : ∀ q : I×ℕ,A q.1) :
    endpoint d U x t N hN pad z∈stateSpace d U a := by
  let w (i : I) := decodeWord (readClock d (fun i=>t-delay x i) N hN pad z i)
  let k (i : I) := cutIndex (d i) (t-delay x i) (N i) (hN i) (fun j=>z (i,j))
  have hw (i : I) : w i=List.ofFn (fun j : Fin (k i)=>z (i,j)) :=
    decode_readClock d (fun i=>t-delay x i) N hN pad z i
  have hd (i : I) : wordDelay d i (w i)=elapsed (d i) (fun j=>z (i,j)) (k i) := by
    rw [hw]
    exact wordDelay_ofFn d (fun i j=>z (i,j)) i (k i)
  change x*element d U t w∈stateSpace d U a
  rcases ht.eq_or_lt with rfl|ht'
  · have hk (i : I) : k i=0 := by
      apply cut_covered
      have h := (state_delay d U a hx i).1
      linarith only [h]
    have hw' : w=fun _=>[] := by
      funext i
      apply List.length_eq_zero_iff.mp
      rw [hw,List.length_ofFn,hk]
    rw [hw',element_zero_empty,mul_one]
    exact hx
  · apply subset_closure
    refine ⟨Subgroup.mul_mem _ (state_group d U a hx)
      (Subgroup.le_topologicalClosure _ (tuple_word_mem d U t w)),fun i=>?_⟩
    have H := residual_bounds (d i) (fun j=>z (i,j)) (delay x i) t (N i) (hN i)
    change 0≤delay x i+elapsed (d i) (fun j=>z (i,j)) (k i)-t ∧ _ ∧ _ at H
    have E : delay (x*element d U t w) i =
      delay x i+elapsed (d i) (fun j=>z (i,j)) (k i)-t := by
      change delay x i+(wordDelay d i (w i)-t)=_
      rw [hd]
      ring
    rw [E]
    refine ⟨H.1,?_⟩
    by_cases hi : k i=0
    · have hBound := (state_delay d U a hx i).2
      have hEq := H.2.2 hi
      linarith only [hBound,hEq,ht']
    · exact (H.2.1 (Nat.pos_of_ne_zero hi)).trans_le (hmax i _)

section Law
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,DecidableEq (A i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

omit [∀ i,DecidableEq (A i)] [∀ i,CompactSpace (G i)] [∀ i,FirstCountableTopology (G i)] in
theorem clock_law_support_inside (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a pad : ∀ i,A i)
    (hmax : ∀ i b,d i b≤d i (a i)) {x : Joint G} (hx : x∈stateSpace d U a)
    {t : ℝ} (ht : 0≤t) :
    (actualLaw p d hd U pad t x).support⊆stateSpace d U a := by
  apply Measure.support_subset_of_isClosed isClosed_closure
  have hMeas : Measurable (endpoint d U x t _ (cutoff_spec d hd (fun i=>t-delay x i)) pad) :=
    endpoint_measurable d U x t _ _ pad
  refine (ae_map_iff hMeas.aemeasurable ?_).2 (ae_of_all _ (fun z=>?_))
  · exact isClosed_closure.measurableSet
  · exact endpoint_stays_in_state d U a hmax hx ht _ _ pad z

theorem support_union_closure_eq_state (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hpos : ∀ i b,0<p i {b}) (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b)
    (U : ∀ i,A i→G i) (a : ∀ i,A i) (hmax : ∀ i b,d i b≤d i (a i))
    {x : Joint G} (hx : x∈stateSpace d U a) :
    closure (⋃ t : Set.Ici (0:ℝ),(actualLaw p d hd U a t x).support)=stateSpace d U a := by
  apply Subset.antisymm
  · exact closure_minimal (Set.iUnion_subset (fun t=>clock_law_support_inside p d hd U a a hmax hx t.2))
      isClosed_closure
  · exact positive_transition_support_dense p hpos d hd U a x (state_group d U a hx)

end Law

#print axioms state_delay
#print axioms state_compact
#print axioms identity_in_state
#print axioms endpoint_stays_in_state
#print axioms clock_law_support_inside
#print axioms support_union_closure_eq_state
end ConditionalPowers.ClockStateLaw
