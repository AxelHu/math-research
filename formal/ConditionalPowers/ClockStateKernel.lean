import ConditionalPowers.ClockInvariantKernel
import ConditionalPowers.ClockStateLaw
import Mathlib.Tactic

/-! Place the actual transition and its equilibrium law on the compact
clock state space, not just on their ambient group. The measurable
retraction is the identity on the state space; its dummy value outside
is never sampled by either measure. -/
noncomputable section
namespace ConditionalPowers.ClockStateKernel
open MeasureTheory Measure Set Topology Filter
open OrdinaryStop ClockStateLaw ClockReachable ClockPositiveSupport JointClockSemigroup
open ClockHaarMass ClockActualInvariant ClockInvariantKernel
open scoped ENNReal
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [∀ i,CompactSpace (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

def restrictToState (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (ha : ∀ i,0<d i (a i)) (x : Joint G) : stateSpace d U a :=
  ⟨if x∈stateSpace d U a then x else 1,by
    split
    · assumption
    · exact identity_in_state d U a ha⟩

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,MeasurableSpace (A i)]
  [∀ i,MeasurableSingletonClass (A i)] [∀ i,CompactSpace (G i)] in
theorem restrictToState_measurable (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (ha : ∀ i,0<d i (a i)) : Measurable (restrictToState d U a ha) :=
  (Measurable.ite isClosed_closure.measurableSet measurable_id measurable_const).subtype_mk

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,MeasurableSpace (A i)]
  [∀ i,MeasurableSingletonClass (A i)] [∀ i,CompactSpace (G i)]
  [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] in
theorem coe_restrictToState_of_mem (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (ha : ∀ i,0<d i (a i)) {x : Joint G} (hx : x∈stateSpace d U a) :
    ((restrictToState d U a ha x : stateSpace d U a) : Joint G)=x := if_pos hx

def stateKernel (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (t : ℝ) (x : stateSpace d U a) : Measure (stateSpace d U a) :=
  (actualLaw p d hd U a t (x:Joint G)).map (restrictToState d U a (fun i=>hd i (a i)))

instance stateKernel_probability
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (t : ℝ) (x : stateSpace d U a) : IsProbabilityMeasure (stateKernel p d hd U a t x) :=
  isProbabilityMeasure_map (restrictToState_measurable d U a (fun i=>hd i (a i))).aemeasurable

omit [∀ i,CompactSpace (G i)] in
theorem actual_ae_state
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (hmax : ∀ i b,d i b≤d i (a i)) {t : ℝ} (ht : 0≤t) (x : stateSpace d U a) :
    ∀ᵐ y ∂actualLaw p d hd U a t (x:Joint G),y∈stateSpace d U a := by
  unfold actualLaw
  refine (ae_map_iff (endpoint_measurable d U (x:Joint G) t _ _ a).aemeasurable ?_).mpr ?_
  · exact isClosed_closure.measurableSet
  · exact ae_of_all _ (fun z=>endpoint_stays_in_state d U a hmax x.2 ht _ _ a z)

omit [∀ i,CompactSpace (G i)] in
theorem stateKernel_map
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (hmax : ∀ i b,d i b≤d i (a i)) {t : ℝ} (ht : 0≤t) (x : stateSpace d U a) :
    (stateKernel p d hd U a t x).map (Subtype.val : stateSpace d U a→Joint G) =
      actualLaw p d hd U a t (x:Joint G) := by
  rw [stateKernel,Measure.map_map measurable_subtype_coe (restrictToState_measurable d U a _)]
  have h := actual_ae_state p d hd U a hmax ht x
  calc
    _ = (actualLaw p d hd U a t (x:Joint G)).map id :=
      Measure.map_congr (h.mono fun y hy=>coe_restrictToState_of_mem d U a _ hy)
    _ = _ := Measure.map_id

def stateEquilibrium (p : ∀ i,Measure (A i)) (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (ha : ∀ i,0<d i (a i)) : Measure (stateSpace d U a) :=
  (equilibriumLaw p d U).map (fun x : clockSubgroup d U=>restrictToState d U a ha (x:Joint G))

omit [∀ i,Nonempty (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem stateEquilibrium_map (p : ∀ i,Measure (A i)) (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (a : ∀ i,A i) (ha : ∀ i,0<d i (a i))
    (hmax : ∀ i b,d i b≤d i (a i)) :
    (stateEquilibrium p d U a ha).map (Subtype.val : stateSpace d U a→Joint G)=
      (equilibriumLaw p d U).map (fun x : clockSubgroup d U=>(x:Joint G)) := by
  change ((equilibriumLaw p d U).map
    (restrictToState d U a ha ∘ (Subtype.val : clockSubgroup d U→Joint G))).map
      (Subtype.val : stateSpace d U a→Joint G)=_
  rw [Measure.map_map measurable_subtype_coe
    ((restrictToState_measurable d U a ha).comp measurable_subtype_coe)]
  apply Measure.map_congr
  filter_upwards [equilibriumLaw_ae_halfOpen p d U (fun i=>d i (a i)) hmax] with x hx
  apply coe_restrictToState_of_mem
  exact subset_closure ⟨x.2,hx⟩

#print axioms stateKernel_map
#print axioms stateEquilibrium_map
end ConditionalPowers.ClockStateKernel
