import ConditionalPowers.ClockPositiveSupport
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-! Independence after the actual bounded shortest stops of the
dependent product of address alphabets. Each stopped word determines
a literal prefix cylinder. The unread address, with each clock's own
shift, has exactly the original law on that cylinder. -/
noncomputable section
namespace ConditionalPowers.ClockFreshTail
open MeasureTheory Measure Set Filter Topology
open OrdinaryStop ProductClockStop ClockPositiveSupport
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I→Type*} [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]

abbrev Addr (A : I→Type*) := ∀ q : I×ℕ,A q.1

def tailEmbedding (n : I→ℕ) : (I×ℕ) ↪ (I×ℕ) where
  toFun q := (q.1,n q.1+q.2)
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    change (i,n i+k)=(j,n j+l) at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have e : k=l := Nat.add_left_cancel h
    subst l
    rfl

def tail (n : I→ℕ) (y : Addr A) : Addr A :=
  fun q=>y (q.1,n q.1+q.2)

omit [Fintype I] [DecidableEq I] [∀ i,MeasurableSingletonClass (A i)] in
theorem tail_measurable (n : I→ℕ) : Measurable (tail (A:=A) n) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

def wordCylinder (n : I→ℕ) (y : Addr A) : Set (Addr A) :=
  (prefixCoords n : Set (I×ℕ)).pi (fun q=>{y q})

theorem wordCylinder_measurable (n : I→ℕ) (y : Addr A) :
    MeasurableSet (wordCylinder n y) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _=>measurableSet_singleton _

theorem prefix_tail_disjoint (n : I→ℕ) (B : Finset (I×ℕ)) :
    Disjoint (prefixCoords n) (B.map (tailEmbedding n)) := by
  refine Finset.disjoint_left.mpr ?_
  intro q hq htail
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp htail
  have H := (prefixCoords_mem n a.1 (n a.1+a.2)).mp hq
  omega

def joinedTarget (n : I→ℕ) (z : Addr A) (T : ∀ q : I×ℕ,Set (A q.1))
    (q : I×ℕ) : Set (A q.1) :=
  if q∈prefixCoords n then {z q} else T (q.1,q.2-n q.1)

omit [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem joinedTarget_prefix (n : I→ℕ) (z : Addr A) (T : ∀ q : I×ℕ,Set (A q.1))
    {q : I×ℕ} (hq : q∈prefixCoords n) :
    joinedTarget n z T q={z q} := if_pos hq

omit [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem joinedTarget_tail (n : I→ℕ) (z : Addr A) (T : ∀ q : I×ℕ,Set (A q.1))
    (q : I×ℕ) :
    joinedTarget n z T (tailEmbedding n q)=T q := by
  have hnot : tailEmbedding n q∉prefixCoords n := by
    intro h
    have H := (prefixCoords_mem n q.1 (n q.1+q.2)).mp h
    omega
  unfold joinedTarget
  rw [if_neg hnot]
  rcases q with ⟨i,k⟩
  change T (i,n i+k-n i)=T (i,k)
  rw [Nat.add_sub_cancel_left]

omit [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem cylinder_and_tail_box (n : I→ℕ) (z : Addr A) (B : Finset (I×ℕ))
    (T : ∀ q : I×ℕ,Set (A q.1)) :
    (tail n ⁻¹' (B : Set (I×ℕ)).pi T) ∩ wordCylinder n z =
      ((prefixCoords n ∪ B.map (tailEmbedding n) : Finset (I×ℕ)) : Set (I×ℕ)).pi
        (joinedTarget n z T) := by
  ext y
  constructor
  · rintro ⟨ht,hp⟩ q hq
    rcases Finset.mem_union.mp hq with hs|ht'
    · rw [joinedTarget_prefix n z T hs]
      exact hp q hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ht'
      rw [joinedTarget_tail]
      exact ht a ha
  · intro h
    refine ⟨fun a ha=>?_,fun q hq=>?_⟩
    · have H := h (tailEmbedding n a) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩))
      rwa [joinedTarget_tail] at H
    · have H := h q (Finset.mem_union_left _ hq)
      rwa [joinedTarget_prefix n z T hq] at H

theorem cylinder_tail_box_mass
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (n : I→ℕ) (z : Addr A) (B : Finset (I×ℕ))
    (T : ∀ q : I×ℕ,Set (A q.1)) (hT : ∀ q,MeasurableSet (T q)) :
    let μ := infinitePi (fun q : I×ℕ=>p q.1)
    μ ((tail n ⁻¹' (B : Set (I×ℕ)).pi T) ∩ wordCylinder n z)=
      μ (wordCylinder n z) * ∏ q∈B,p q.1 (T q) := by
  intro μ
  rw [cylinder_and_tail_box]
  have hM (q : I×ℕ) : MeasurableSet (joinedTarget n z T q) := by
    unfold joinedTarget
    split
    · exact measurableSet_singleton _
    · exact hT _
  rw [infinitePi_pi _ (fun q _=>hM q),
    Finset.prod_union (prefix_tail_disjoint n B),Finset.prod_map]
  unfold wordCylinder
  rw [infinitePi_pi _ (fun _ _=>measurableSet_singleton _)]
  congr 1
  · exact Finset.prod_congr rfl (fun q hq=>by rw [joinedTarget_prefix n z T hq])
  · exact Finset.prod_congr rfl (fun q _=>by rw [joinedTarget_tail]; rfl)

theorem tail_on_wordCylinder
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (n : I→ℕ) (z : Addr A) :
    let μ := infinitePi (fun q : I×ℕ=>p q.1)
    Measure.map (tail n) (μ.restrict (wordCylinder n z))=(μ (wordCylinder n z)) • μ := by
  intro μ
  let C := wordCylinder n z
  let c := μ C
  have hC := wordCylinder_measurable n z
  by_cases hc : c=0
  · have hz : μ.restrict C=0 := Measure.restrict_eq_zero.mpr hc
    rw [hz,Measure.map_zero,show μ (wordCylinder n z)=0 from hc,zero_smul]
  have hTop : c≠∞ := measure_ne_top μ C
  let ν := c⁻¹ • Measure.map (tail n) (μ.restrict C)
  have hν : ν=μ := by
    apply eq_infinitePi
    intro B T hT
    have hBox : MeasurableSet ((B : Set (I×ℕ)).pi T) :=
      MeasurableSet.pi B.countable_toSet (fun q _=>hT q)
    change c⁻¹ * (Measure.map (tail n) (μ.restrict C)) ((B : Set (I×ℕ)).pi T)=_
    rw [Measure.map_apply (tail_measurable n) hBox,Measure.restrict_apply (hBox.preimage (tail_measurable n)),
      cylinder_tail_box_mass p n z B T hT,←mul_assoc,ENNReal.inv_mul_cancel hc hTop,one_mul]
  have e := congrArg (fun m : Measure (Addr A)=>c • m) hν
  simpa only [ν,smul_smul,ENNReal.mul_inv_cancel hc hTop,one_smul,C,c] using e

theorem fresh_tail_on_actual_stops
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),s i≤elapsed (d i) z (N i)) (pad : ∀ i,A i) (z : Addr A) :
    let μ := infinitePi (fun q : I×ℕ=>p q.1)
    let W := fun y i=>readClock d s N hN pad y i
    let C := W ⁻¹' {W z}
    let n := fun i=>(W z i).1.val
    Measure.map (tail n) (μ.restrict C)=μ C • μ := by
  intro μ W C n
  have hC : C=wordCylinder n z := readClock_fiber d s N hN pad z
  rw [hC,tail_on_wordCylinder]

#print axioms cylinder_tail_box_mass
#print axioms tail_on_wordCylinder
#print axioms fresh_tail_on_actual_stops

section ProductLaw

variable {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [Fintype W] [MeasurableSingletonClass W]

/-- Assemble all fibrewise renewal identities into the joint law. This
handles also unreachable words, whose fibres have mass zero. -/
theorem product_law_of_finite_fibres
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (read : X→W) (hRead : Measurable read) (rest : W→X→Y)
    (hRest : ∀ w,Measurable (rest w))
    (hFibre : ∀ w,Measure.map (rest w) (μ.restrict (read ⁻¹' {w})) =
      (μ (read ⁻¹' {w})) • ν) :
    Measure.map (fun x=>(read x,rest (read x) x)) μ=(Measure.map read μ).prod ν := by
  classical
  let K (x : X) := (read x,rest (read x) x)
  have hPair : Measurable (fun wx : W×X=>rest wx.1 wx.2) :=
    measurable_from_prod_countable_right (fun w=>hRest w)
  have hTail : Measurable (fun x=>rest (read x) x) :=
    hPair.comp (hRead.prodMk measurable_id)
  have hK : Measurable K := hRead.prodMk hTail
  letI : IsFiniteMeasure (μ.map read) := isFiniteMeasure_map μ read
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply hK (hs.prod ht),Measure.map_apply hRead hs]
  let B : Finset W := Finset.univ.filter fun w=>w∈s
  let F (w : W) : Set X := (rest w ⁻¹' t) ∩ (read ⁻¹' {w})
  let G (w : W) : Set X := read ⁻¹' {w}
  have hF : K ⁻¹' (s×ˢt)=⋃ w∈B,F w := by
    ext x
    constructor
    · intro h
      exact mem_iUnion₂.mpr ⟨read x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩,h.2,rfl⟩
    · intro h
      obtain ⟨w,hw,ht,hx⟩ := mem_iUnion₂.mp h
      change read x=w at hx
      change read x∈s ∧ rest (read x) x∈t
      rw [hx]
      exact ⟨(Finset.mem_filter.mp hw).2,ht⟩
  have hG : read ⁻¹' s=⋃ w∈B,G w := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion₂.mpr ⟨read x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    · intro hx
      obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp hx
      change read x=w at h
      change read x∈s
      rw [h]
      exact (Finset.mem_filter.mp hw).2
  have hGd : Set.PairwiseDisjoint (↑B : Set W) G := by
    intro u _ w _ hne
    exact Set.disjoint_left.mpr (fun x hx hx'=>hne ((show read x=u from hx).symm.trans hx'))
  have hFd : Set.PairwiseDisjoint (↑B : Set W) F := by
    intro u hu w hw hne
    exact (hGd hu hw hne).mono inter_subset_right inter_subset_right
  rw [hF,hG,measure_biUnion_finset hFd (fun w _=>((hRest w) ht).inter (hRead (measurableSet_singleton _))),
    measure_biUnion_finset hGd (fun w _=>hRead (measurableSet_singleton _)),Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _=>?_
  have h := congrArg (fun m : Measure Y=>m t) (hFibre w)
  change (Measure.map (rest w) (μ.restrict (read ⁻¹' {w}))) t=(μ (read ⁻¹' {w}) • ν) t at h
  rw [Measure.map_apply (hRest w) ht,Measure.restrict_apply ((hRest w) ht)] at h
  exact h

end ProductLaw

variable [∀ i,Fintype (A i)]

theorem actual_stops_joint_fresh_law
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ)
    (hN : ∀ i (z : ℕ→A i),s i≤elapsed (d i) z (N i)) (pad : ∀ i,A i) :
    let μ := infinitePi (fun q : I×ℕ=>p q.1)
    let W := fun y i=>readClock d s N hN pad y i
    Measure.map (fun y=>(W y,tail (fun i=>(W y i).1.val) y)) μ=(Measure.map W μ).prod μ := by
  intro μ W
  have hW : Measurable W := measurable_pi_lambda _ fun i=>
    (stop_measurable (d i) (s i) (N i) (hN i) (pad i)).comp
      (measurable_pi_lambda _ fun k=>measurable_pi_apply (i,k))
  refine product_law_of_finite_fibres μ μ W hW
    (fun w=>tail (fun i=>(w i).1.val)) (fun _=>tail_measurable _) (fun w=>?_ )
  by_cases h : ∃ y,W y=w
  · obtain ⟨y,rfl⟩ := h
    exact fresh_tail_on_actual_stops p d s N hN pad y
  · have e : W ⁻¹' {w}=∅ := eq_empty_iff_forall_notMem.mpr fun y hy=>h ⟨y,hy⟩
    rw [e,Measure.restrict_empty,Measure.map_zero,measure_empty,zero_smul]

#print axioms product_law_of_finite_fibres
#print axioms actual_stops_joint_fresh_law

end ConditionalPowers.ClockFreshTail
