import ConditionalPowers.ClockEndpointComposition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The actual clock law has the Markov composition law for all bounded
measurable ambient observables. The proof uses the original independent
address law and each coordinate's own shortest prefix and fresh tail. -/
noncomputable section
namespace ConditionalPowers.ClockConcreteSemigroup
open MeasureTheory Measure Set Filter Topology
open OrdinaryStop ProductClockStop ClockPositiveSupport ClockFreshTail
open ClockReachable ClockEndpointComposition JointClockSemigroup
open scoped ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)]
variable [MeasurableSpace (Joint G)] [MeasurableSingletonClass (Joint G)]

theorem actualLaw_semigroup_integral
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (x : Joint G) {t u : ℝ} (hu : 0≤u)
    (f : Joint G→ℝ) (hf : Measurable f) {C : ℝ} (hBound : ∀ y,‖f y‖≤C) :
    (∫ y,f y ∂actualLaw p d hd U a (t+u) x)=
      ∫ y,(∫ v,f v ∂actualLaw p d hd U a u y) ∂actualLaw p d hd U a t x := by
  let μ := infinitePi (fun q : I×ℕ=>p q.1)
  let N := cutoff d hd (fun i=>t-delay x i)
  let hN := cutoff_spec d hd (fun i=>t-delay x i)
  let W (z : Addr A) (i : I) := readClock d (fun i=>t-delay x i) N hN a z i
  let fromWord (w : ∀ i,Word (A i) (N i)) : Joint G :=
    x*element d U t (fun i=>decodeWord (w i))
  let E (v : Joint G) (u : ℝ) : Addr A→Joint G :=
    endpoint d U v u _ (cutoff_spec d hd (fun i=>u-delay v i)) a
  have hE (v u) : Measurable (E v u) := endpoint_measurable d U v u _ _ a
  have hW : Measurable W := measurable_pi_lambda _ fun i=>
    (stop_measurable (d i) (t-delay x i) (N i) (hN i) (a i)).comp
      (measurable_pi_lambda _ fun k=>measurable_pi_apply (i,k))
  have hFrom : Measurable fromWord := measurable_of_countable _
  let Coded (z : Addr A) := (W z,tail (fun i=>(W z i).1.val) z)
  let step (wz : (∀ i,Word (A i) (N i))×Addr A) : Joint G := E (fromWord wz.1) u wz.2
  have hStep : Measurable step := measurable_from_prod_countable_right (fun w=>hE (fromWord w) u)
  have hJoint : μ.map Coded=(μ.map W).prod μ :=
    actual_stops_joint_fresh_law p d (fun i=>t-delay x i) N hN a
  have hCoded : Measurable Coded := by
    have hPair : Measurable (fun wz : (∀ i,Word (A i) (N i))×Addr A=>
        tail (fun i=>(wz.1 i).1.val) wz.2) :=
      measurable_from_prod_countable_right (fun w=>tail_measurable (A:=A) (fun i=>(w i).1.val))
    exact hW.prodMk (hPair.comp (hW.prodMk measurable_id))
  have hAssoc : step ∘ Coded=E x (t+u) := by
    funext z
    exact endpoint_composes d U x hu N hN a z _ _ _ _
  have hMap : actualLaw p d hd U a (t+u) x = ((μ.map W).prod μ).map step := by
    rw [←hJoint,Measure.map_map hStep hCoded,hAssoc]
    rfl
  let g (y : Joint G) := ∫ v,f v ∂actualLaw p d hd U a u y
  letI : IsFiniteMeasure (μ.map W) := isFiniteMeasure_map μ W
  have hF : Integrable (f ∘ step) ((μ.map W).prod μ) := by
    exact (integrable_const C).mono' ((hf.comp hStep).aestronglyMeasurable)
      (ae_of_all _ fun w=>hBound (step w))
  rw [hMap,integral_map hStep.aemeasurable hf.aestronglyMeasurable]
  change (∫ wz,(f ∘ step) wz ∂(μ.map W).prod μ)=_
  rw [integral_prod _ hF]
  change (∫ w,(∫ z,f (step (w,z)) ∂μ) ∂μ.map W)=_
  have hk : ∀ w,(∫ z,f (step (w,z)) ∂μ)=g (fromWord w) := by
    intro w
    have e : (∫ z,f (E (fromWord w) u z) ∂μ)=∫ v,f v ∂μ.map (E (fromWord w) u) :=
      (integral_map (hE _ _).aemeasurable hf.aestronglyMeasurable).symm
    exact e
  simp_rw [hk]
  have hWord : actualLaw p d hd U a t x=(μ.map W).map fromWord := by
    rw [Measure.map_map hFrom hW]
    rfl
  have hs : (Set.range fromWord).Countable := Set.countable_range _
  have hMeas : Measurable ((Set.range fromWord).indicator g) := by
    have hZero : Measurable (fun _ : Joint G=>(0:ℝ)) := measurable_const
    refine hZero.measurable_of_countable_ne (hs.mono fun y hDiff=>?_ )
    by_contra hOut
    exact hDiff (indicator_of_notMem hOut _).symm
  have hAE : ∀ᵐ y ∂(μ.map W).map fromWord,y∈Set.range fromWord :=
    (ae_map_iff hFrom.aemeasurable hs.measurableSet).mpr (ae_of_all _ (fun w=>mem_range_self w))
  have hg : AEStronglyMeasurable g ((μ.map W).map fromWord) :=
    hMeas.aestronglyMeasurable.congr (hAE.mono fun y hy=>indicator_of_mem hy g)
  rw [hWord]
  exact (integral_map hFrom.aemeasurable hg).symm

#print axioms actualLaw_semigroup_integral
end ConditionalPowers.ClockConcreteSemigroup
