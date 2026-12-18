import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

/-! For the actual infinite product address law, fixing finite
prefix coordinates leaves any disjoint injectively reindexed tail
with its original product law. This is an equality of measures on
infinite tails, proved on all finite measurable cylinders. -/
noncomputable section
namespace ConditionalPowers.IndependentSuffix
open MeasureTheory Measure Set Finset ProbabilityTheory
open scoped ENNReal
variable {I J A : Type*} [MeasurableSpace A]

def atCoords (e : J ↪ I) (x : I→A) : J→A := fun j=>x (e j)

theorem atCoords_measurable (e : J ↪ I) : Measurable (atCoords (A:=A) e) :=
  measurable_pi_lambda _ fun j=>measurable_pi_apply (e j)

theorem independent_suffix
    (p : I→Measure A) [∀ i,IsProbabilityMeasure (p i)] (B : Finset I)
    (spec : I→Set A) (hSpec : ∀ i∈B,MeasurableSet (spec i))
    (e : J ↪ I) (hDisj : ∀ j,e j∉B)
    (hB : infinitePi p ((B:Set I).pi spec)≠0) :
    (ProbabilityTheory.cond (infinitePi p) ((B:Set I).pi spec)).map (atCoords e)=
      infinitePi (fun j=>p (e j)) := by
  classical
  let μ := infinitePi p
  let E := (B:Set I).pi spec
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ E) := cond_isProbabilityMeasure hB
  letI : IsProbabilityMeasure ((ProbabilityTheory.cond μ E).map (atCoords (A:=A) e)) :=
    isProbabilityMeasure_map (atCoords_measurable e).aemeasurable
  apply eq_infinitePi
  intro C t ht
  let C' := C.map e
  let U (i : I) : Set A := if i∈B then spec i else if h : ∃ j,e j=i then t h.choose else univ
  have hb (i : I) (hi : i∈B) : U i=spec i := by simp [U,hi]
  have he (j : J) : U (e j)=t j := by
    have h : ∃ k,e k=e j := ⟨j,rfl⟩
    have hh : h.choose=j := e.injective h.choose_spec
    simp only [U,hDisj j,if_false,dif_pos h]
    exact congrArg t hh
  have hDis : Disjoint B C' := by
    refine Finset.disjoint_left.mpr fun i hi hc=>?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hc
    exact hDisj j hi
  have hP : E=(B:Set I).pi U := by
    ext x
    exact ⟨fun h i hi=>hb i hi ▸ h i hi,fun h i hi=>(hb i hi).symm ▸ h i hi⟩
  have hT : (atCoords (A:=A) e)⁻¹' ((C:Set J).pi t)=(C':Set I).pi U := by
    ext x
    constructor
    · intro hx i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact (he j).symm ▸ hx j hj
    · intro hx j hj
      exact he j ▸ hx (e j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  have hUnion : ((B:Set I).pi U)∩((C':Set I).pi U)=((B∪C':Finset I):Set I).pi U := by
    ext x
    constructor
    · intro hx i hi
      rcases Finset.mem_union.mp hi with h|h
      · exact hx.1 i h
      · exact hx.2 i h
    · intro hx
      exact ⟨fun i hi=>hx i (Finset.mem_union_left _ hi),
        fun i hi=>hx i (Finset.mem_union_right _ hi)⟩
  have hUM (i : I) (hi : i∈B∪C') : MeasurableSet (U i) := by
    rcases Finset.mem_union.mp hi with h|h
    · rw [hb _ h]
      exact hSpec _ h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      rw [he]
      exact ht _
  have hC : MeasurableSet ((C:Set J).pi t) :=
    MeasurableSet.pi C.countable_toSet (fun j _=>ht j)
  have hEq : μ (((B∪C':Finset I):Set I).pi U) =
      μ E * ∏ j∈C,p (e j) (t j) := by
    unfold μ
    rw [Measure.infinitePi_pi _ hUM,Finset.prod_union hDis,hP,Measure.infinitePi_pi _ (fun i hi=>hUM i (Finset.mem_union_left _ hi))]
    congr 1
    unfold C'
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl (fun j _=>by rw [he])
  change ((ProbabilityTheory.cond μ E).map (atCoords e)) ((C:Set J).pi t)=_
  rw [Measure.map_apply (atCoords_measurable e) hC,ProbabilityTheory.cond_apply' ((atCoords_measurable e) hC),
    hT]
  nth_rw 2 [hP]
  rw [hUnion,hEq,← mul_assoc,ENNReal.inv_mul_cancel hB (measure_ne_top μ E),one_mul]

/-- Ordinary i.i.d. address words: after a specified finite word the
actual infinite suffix law is unchanged. -/
theorem iid_drop_conditioned
    (p : Measure A) [IsProbabilityMeasure p] [MeasurableSingletonClass A]
    (N : ℕ) (w : Fin N→A)
    (hP : infinitePi (fun _ : ℕ=>p) {x : ℕ→A | ∀ i : Fin N,x i=w i}≠0) :
    (ProbabilityTheory.cond (infinitePi (fun _ : ℕ=>p)) {x : ℕ→A | ∀ i : Fin N,x i=w i}).map
      (fun x (n : ℕ)=>x (N+n))=infinitePi (fun _ : ℕ=>p) := by
  classical
  let spec (i : ℕ) : Set A := if hi : i<N then {w ⟨i,hi⟩} else univ
  have hEq : ((Finset.range N : Finset ℕ):Set ℕ).pi spec={x : ℕ→A | ∀ i : Fin N,x i=w i} := by
    ext x
    constructor
    · intro h i
      have hi := h i (Finset.mem_range.mpr i.isLt)
      simpa only [spec,dif_pos i.isLt,Set.mem_singleton_iff] using hi
    · intro h i hi
      have hi' := Finset.mem_range.mp hi
      simpa only [spec,dif_pos hi',Set.mem_singleton_iff] using h ⟨i,hi'⟩
  let e : ℕ ↪ ℕ := ⟨fun n=>N+n,fun _ _ h=>Nat.add_left_cancel h⟩
  have hS (i : ℕ) (hi : i∈Finset.range N) : MeasurableSet (spec i) := by
    simp only [spec,dif_pos (Finset.mem_range.mp hi),measurableSet_singleton]
  have hD (j : ℕ) : e j∉Finset.range N := by
    rw [Finset.mem_range]
    change ¬N+j<N
    omega
  have H := independent_suffix (fun _ : ℕ=>p) (Finset.range N) spec hS e hD (hEq.symm ▸ hP)
  rw [hEq] at H
  exact H

#print axioms independent_suffix
#print axioms iid_drop_conditioned
end ConditionalPowers.IndependentSuffix
