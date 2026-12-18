import ConditionalPowers.ClockTimeMeasurability
import ConditionalPowers.ClockStateLaw
import Mathlib.Tactic

/-! Joint state, time and address measurability for the actual clock law
on bounded time windows. The compact state support supplies the uniform
lower bound of zero on all residual delays. -/
noncomputable section
namespace ConditionalPowers.ClockParamMeasurable
open MeasureTheory Measure Set Filter Topology Multiplicative
open OrdinaryStop ProductClockStop ClockPositiveSupport ClockTimeMeasurability
open ClockStateLaw ClockReachable ClockReturnWords JointClockSemigroup
open scoped ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,DecidableEq (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] [MeasurableMul₂ (Joint G)]

section Parameter
variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 1200000 in
omit [DecidableEq I] [∀ i,Nonempty (A i)] [∀ i,DecidableEq (A i)] in
theorem parameter_endpoint_measurable
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (x : X→Joint G) (hx : Measurable x) (r : X→ℝ) (hr : Measurable r)
    (z : X→∀ q : I×ℕ,A q.1) (hz : ∀ q,Measurable (fun v=>z v q))
    (N : I→ℕ) (hN : ∀ v i (w : ℕ→A i),r v-delay (x v) i≤elapsed (d i) w (N i))
    (pad : ∀ i,A i) :
    Measurable (fun v=>endpoint d U (x v) (r v) N (hN v) pad (z v)) := by
  let R (v : X) (i : I) := readClock d (fun i=>r v-delay (x v) i) N (hN v) pad (z v) i
  have hR : Measurable R := by
    apply measurable_pi_lambda
    intro i
    exact stop_time_measurable (d i) _ (hr.sub ((continuous_delay i).measurable.comp hx))
      (fun v k=>z v (i,k)) (fun k=>hz (i,k)) (N i) (fun v=>hN v i) (pad i)
  let Obs (w : ∀ i,Word (A i) (N i)) (t : ℝ) : Joint G := element d U t (fun i=>decodeWord (w i))
  have hV (w) : Measurable (Obs w) := by
    have H := (endpoint_continuous_in_time d U (1:Joint G) (fun i=>decodeWord (w i))).measurable
    simpa only [one_mul] using H
  have W : Measurable (fun wr : (∀ i,Word (A i) (N i))×ℝ=>Obs wr.1 wr.2) :=
    measurable_from_prod_countable_right (fun w=>hV w)
  have hWord : Measurable (fun v : X=>Obs (R v) (r v)) := W.comp (hR.prodMk hr)
  exact hx.mul hWord

end Parameter

omit [∀ i,DecidableEq (A i)] in
theorem bounded_clock_observation_joint_measurable
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    (a pad : ∀ i,A i) (T : ℝ) :
    Measurable (fun q : (stateSpace d U a) × (Set.Icc (0:ℝ) T) × (∀ q : I×ℕ,A q.1)=>
      endpoint d U (q.1:Joint G) (q.2.1:ℝ)
        _ (cutoff_spec d hd (fun i=>(q.2.1:ℝ)-delay (q.1:Joint G) i)) pad q.2.2) := by
  let X := (stateSpace d U a) × (Set.Icc (0:ℝ) T) × (∀ q : I×ℕ,A q.1)
  let x (q : X) := (q.1:Joint G)
  let t (q : X) := (q.2.1:ℝ)
  let z (q : X) := q.2.2
  let N := cutoff d hd (fun _=>T)
  have hN (q : X) (i : I) (w : ℕ→A i) :
      t q-delay (x q) i≤elapsed (d i) w (N i) := by
    have hD := (state_delay d U a q.1.2 i).1
    exact (by have hT := q.2.1.2.2; dsimp only [x,t]; linarith only [hT,hD] :
      t q-delay (x q) i≤T).trans (cutoff_spec d hd (fun _=>T) i w)
  have H := parameter_endpoint_measurable d U x (measurable_subtype_coe.comp measurable_fst)
    t (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
    z (fun i=>(measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)) N hN pad
  convert H using 1

#print axioms parameter_endpoint_measurable
#print axioms bounded_clock_observation_joint_measurable
end ConditionalPowers.ClockParamMeasurable
