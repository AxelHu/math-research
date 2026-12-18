import ConditionalPowers.ClockStateLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The ordinary shortest-prefix reader with a variable threshold
is jointly measurable in time and the complete address. -/
noncomputable section
namespace ConditionalPowers.ClockTimeMeasurability
open MeasureTheory Measure Set Filter Topology Multiplicative
open OrdinaryStop ClockComposition ClockPositiveSupport ClockReachable JointClockSemigroup

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

theorem elapsed_measurable [Countable B] [MeasurableSingletonClass B]
    (d : B→ℝ) (z : X→ℕ→B) (hz : ∀ i,Measurable (fun x=>z x i)) (k : ℕ) :
    Measurable (fun x=>elapsed d (z x) k) := by
  unfold elapsed
  exact Finset.measurable_sum _ (fun i _=>(measurable_of_countable d).comp (hz i))

omit [MeasurableSpace B] in
theorem cut_measurable (d : B→ℝ) (s : X→ℝ) (hs : Measurable s)
    (z : X→ℕ→B) (hD : ∀ k,Measurable (fun x=>elapsed d (z x) k))
    (N : ℕ) (hN : ∀ x (w : ℕ→B),s x≤elapsed d w N) :
    Measurable (fun x=>cutIndex d (s x) N (hN x) (z x)) := by
  apply measurable_to_countable'
  intro k
  have E : {x | cutIndex d (s x) N (hN x) (z x)=k} =
      {x | s x≤elapsed d (z x) k} ∩ ⋂ j : Fin k, {x | elapsed d (z x) j<s x} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · intro h
      refine ⟨?_ ,fun j=>?_⟩
      · have H := cutIndex_hits d (s x) N (hN x) (z x)
        rwa [h] at H
      · have hj : (j:ℕ)<cutIndex d (s x) N (hN x) (z x) := h.symm ▸ j.isLt
        exact lt_of_not_ge (cut_before_not_hit d (s x) N (hN x) (z x) hj)
    · intro h
      apply cut_eq_of_first _ _ _ _ _ _ h.1
      intro j hj
      exact not_le_of_gt (h.2 ⟨j,hj⟩)
  rw [show (fun x=>cutIndex d (s x) N (hN x) (z x)) ⁻¹' {k} =
    {x | cutIndex d (s x) N (hN x) (z x)=k} by rfl,E]
  exact (measurableSet_le hs (hD k)).inter (MeasurableSet.iInter fun j=>measurableSet_lt (hD j) hs)

theorem stop_time_measurable [Fintype B] [MeasurableSingletonClass B]
    (d : B→ℝ) (s : X→ℝ) (hs : Measurable s) (z : X→ℕ→B)
    (hz : ∀ i,Measurable (fun x=>z x i)) (N : ℕ)
    (hN : ∀ x (w : ℕ→B),s x≤elapsed d w N) (pad : B) :
    Measurable (fun x=>stoppedWord d (s x) N (hN x) pad (z x)) := by
  let c (x : X) := cutIndex d (s x) N (hN x) (z x)
  have hc : Measurable c := cut_measurable d s hs z (elapsed_measurable d z hz) N hN
  have h₁ : Measurable (fun x : X=>(⟨c x,Nat.lt_succ_of_le (cutIndex_le d (s x) N (hN x) (z x))⟩:Fin (N+1))) := by
    apply measurable_to_countable'
    intro k
    have E : (fun x : X=>(⟨c x,Nat.lt_succ_of_le (cutIndex_le d (s x) N (hN x) (z x))⟩:Fin (N+1))) ⁻¹' {k}
      = c ⁻¹' {(k:ℕ)} := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff]
      exact ⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
    rw [E]
    exact hc (measurableSet_singleton _)
  have h₂ : Measurable (fun x (k : Fin N)=>if (k:ℕ)<c x then z x k else pad) := by
    apply measurable_pi_lambda
    intro k
    exact Measurable.ite (measurableSet_lt measurable_const hc) (hz k) measurable_const
  exact h₁.prodMk h₂

section Joint
variable {I : Type*} [Fintype I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

def timeEndpoint (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (x : Joint G) (r : X→ℝ)
    (z : X→∀ q : I×ℕ,A q.1) (N : I→ℕ)
    (hN : ∀ v i (w : ℕ→A i),r v-delay x i≤elapsed (d i) w (N i)) (pad : ∀ i,A i)
    (v : X) : Joint G :=
  endpoint d U x (r v) N (hN v) pad (z v)

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
    [∀ i,MeasurableSingletonClass (A i)] [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] in
theorem endpoint_continuous_in_time (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (x : Joint G) (w : ∀ i,List (A i)) :
    Continuous (fun t : ℝ=>x*element d U t w) := by
  apply continuous_const.mul
  apply continuous_pi
  intro i
  change Continuous (fun t : ℝ=>
    (ofAdd (ClockReturnWords.wordDelay d i (w i)-t),ClockReturnWords.wordRotation U i (w i)))
  exact (continuous_ofAdd.comp (continuous_const.sub continuous_id)).prodMk continuous_const

theorem timeEndpoint_measurable (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (x : Joint G)
    (r : X→ℝ) (hr : Measurable r) (z : X→∀ q : I×ℕ,A q.1)
    (hz : ∀ q,Measurable (fun v=>z v q)) (N : I→ℕ)
    (hN : ∀ v i (w : ℕ→A i),r v-delay x i≤elapsed (d i) w (N i)) (pad : ∀ i,A i) :
    Measurable (timeEndpoint d U x r z N hN pad) := by
  let R (v : X) (i : I) := readClock d (fun i=>r v-delay x i) N (hN v) pad (z v) i
  have hR : Measurable R := by
    apply measurable_pi_lambda
    intro i
    exact stop_time_measurable (d i) _ (hr.sub measurable_const)
      (fun v k=>z v (i,k)) (fun k=>hz (i,k)) (N i) (fun v=>hN v i) (pad i)
  intro V hV
  have E : timeEndpoint d U x r z N hN pad ⁻¹' V =
    ⋃ W : (∀ i,Word (A i) (N i)), R ⁻¹' {W} ∩
      (fun v=>x*element d U (r v) (fun i=>decodeWord (W i))) ⁻¹' V := by
    ext v
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    exact ⟨fun h=>⟨R v,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  rw [E]
  exact MeasurableSet.iUnion fun W=>(hR (measurableSet_singleton _)).inter
    (((endpoint_continuous_in_time d U x _).measurable.comp hr) hV)

end Joint

#print axioms cut_measurable
#print axioms stop_time_measurable
#print axioms timeEndpoint_measurable
end ConditionalPowers.ClockTimeMeasurability
