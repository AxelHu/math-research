import ConditionalPowers.ClockStateKernel
import ConditionalPowers.ClockObserverTime
import ConditionalPowers.ClockBindIntegral
import ConditionalPowers.ClockConcreteSemigroup
import Mathlib.Tactic

/-! The actual real-time averages retain their Haar mean, and their
Markov harmonicity defect after any fixed nonnegative step is bounded
by the two end intervals. Both identities concern the actual kernel. -/
noncomputable section
namespace ConditionalPowers.ClockCesaroStationarity
open MeasureTheory Measure Set Topology Filter
open OrdinaryStop ClockStateLaw ClockReachable ClockPositiveSupport JointClockSemigroup
open ClockHaarMass ClockActualInvariant ClockInvariantKernel ClockStateKernel
open ClockEquicontinuity ClockAverageFubini ClockObserverTime ClockBindIntegral ClockConcreteSemigroup
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [∀ i,CompactSpace (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] [MeasurableMul₂ (Joint G)]
variable [MeasurableSingletonClass (Joint G)]

omit [∀ i,CompactSpace (G i)] [MeasurableSingletonClass (Joint G)] in
theorem windowObservation_fixed_measurable
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (f : Joint G→ℝ) (hf : Measurable f) {t : ℝ} (ht : 0≤t) :
    Measurable (fun x : stateSpace d U a=>∫ y,f y ∂actualLaw p d hd U a t (x:Joint G)) := by
  let z : Icc (0:ℝ) t := ⟨t,ht,le_rfl⟩
  exact (windowExpectation_measurable p d hd U a t f hf).comp
    (measurable_id.prodMk (measurable_const (a:=z)))

omit [∀ i,CompactSpace (G i)] in
theorem clockMean_state_harmonicity_bound
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i) (a : ∀ i,A i)
    (hmax : ∀ i b,d i b≤d i (a i)) (f : Joint G→ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ y,‖f y‖≤C) (x : stateSpace d U a)
    {s T : ℝ} (hs : 0≤s) (hT : 0<T) :
    ‖(∫ z : stateSpace d U a,clockMean p d hd U a f T (z:Joint G)
      ∂stateKernel p d hd U a s x)-clockMean p d hd U a f T (x:Joint G)‖≤2*C*s/T := by
  let ν := stateKernel p d hd U a s x
  rw [clockMean_fubini p d hd U a T f hf C hC ν]
  have e : (∫ t in Icc 0 T,∫ z : stateSpace d U a,
      (∫ y,f y ∂actualLaw p d hd U a t (z:Joint G)) ∂ν)=
      ∫ t in Icc 0 T,∫ y,f y ∂actualLaw p d hd U a (t+s) (x:Joint G) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    let g (y : Joint G) := ∫ v,f v ∂actualLaw p d hd U a t y
    have hMap := stateKernel_map p d hd U a hmax hs x
    have hG : AEStronglyMeasurable g (actualLaw p d hd U a s (x:Joint G)) := by
      rw [← hMap]
      exact (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).aestronglyMeasurable_map_iff.mpr
        (windowObservation_fixed_measurable p d hd U a f hf ht.1).aestronglyMeasurable
    have eG := integral_map (μ:=ν) (f:=g) (φ:=(Subtype.val : stateSpace d U a→Joint G))
      (by exact measurable_subtype_coe.aemeasurable) (by rwa [hMap] : AEStronglyMeasurable g (ν.map Subtype.val))
    rw [hMap] at eG
    change (∫ z : stateSpace d U a,g (z:Joint G) ∂ν)=_
    rw [← eG]
    change (∫ y,g y ∂actualLaw p d hd U a s (x:Joint G)) = ∫ y,f y ∂actualLaw p d hd U a (t+s) (x:Joint G)
    rw [add_comm t s]
    exact (actualLaw_semigroup_integral p d hd U a (x:Joint G) ht.1 f hf hC).symm
  rw [e]
  exact actual_time_shift_rate p d hd U a f hf hC x hs hT

omit [MeasurableSingletonClass (Joint G)] in
theorem clockMean_retains_equilibrium_mean
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i)
    [MeasurableMul (clockSubgroup d U)]
    (a : ∀ i,A i) (hmax : ∀ i b,d i b≤d i (a i))
    {ε : ℝ} (hε : 0<ε) (hLower : ∀ i b,ε≤d i b)
    (f : Joint G→ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ y,‖f y‖≤C)
    {T : ℝ} (hT : 0<T) :
    (∫ x : stateSpace d U a,clockMean p d hd U a f T (x:Joint G) ∂
      stateEquilibrium p d U a (fun i=>hd i (a i))) =
      ∫ x : clockSubgroup d U,f (x:Joint G) ∂equilibriumLaw p d U := by
  let μ := equilibriumLaw p d U
  let ha (i : I) := hd i (a i)
  let H := restrictToState d U a ha
  let σ := stateEquilibrium p d U a ha
  letI : IsProbabilityMeasure μ := equilibriumLaw_probability p d U _ hmax hε hLower
  have hM : Measurable (fun x : clockSubgroup d U=>H (x:Joint G)) :=
    (restrictToState_measurable d U a ha).comp measurable_subtype_coe
  letI : IsProbabilityMeasure σ := isProbabilityMeasure_map hM.aemeasurable
  rw [clockMean_fubini p d hd U a T f hf C hC σ]
  let mean := ∫ x : clockSubgroup d U,f (x:Joint G) ∂μ
  have e (t : ℝ) (ht : t∈Icc 0 T) :
      (∫ z : stateSpace d U a,(∫ y,f y ∂actualLaw p d hd U a t (z:Joint G)) ∂σ)=mean := by
    let g (z : stateSpace d U a) := ∫ y,f y ∂actualLaw p d hd U a t (z:Joint G)
    have hG := windowObservation_fixed_measurable p d hd U a f hf ht.1
    change (∫ z,g z ∂μ.map (fun x : clockSubgroup d U=>H (x:Joint G)))=_
    rw [integral_map hM.aemeasurable hG.aestronglyMeasurable]
    have he : (fun x : clockSubgroup d U=>g (H (x:Joint G))) =ᵐ[μ]
        (fun x=>∫ y,f y ∂actualLaw p d hd U a t (x:Joint G)) := by
      filter_upwards [equilibriumLaw_ae_halfOpen p d U (fun i=>d i (a i)) hmax] with x hx
      dsimp only [g,H]
      rw [coe_restrictToState_of_mem d U a ha (subset_closure ⟨x.2,hx⟩)]
    rw [integral_congr_ae he,
      ← integral_bind_bounded μ (fun x=>actualLaw p d hd U a t (x:Joint G))
        (actualLaw_equilibrium_aemeasurable p d hd U a t hε hLower) f hf hC,
      equilibrium_actual_bind p d hd U a ht.1 hε hLower]
    exact integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable
  change ((∫ t in Icc 0 T,∫ z : stateSpace d U a,
    (∫ y,f y ∂actualLaw p d hd U a t (z:Joint G)) ∂σ)/T)=mean
  rw [setIntegral_congr_fun measurableSet_Icc e,setIntegral_const,measureReal_def,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT.le,smul_eq_mul]
  exact mul_div_cancel_left₀ mean hT.ne'

#print axioms clockMean_state_harmonicity_bound
#print axioms clockMean_retains_equilibrium_mean
end ConditionalPowers.ClockCesaroStationarity
