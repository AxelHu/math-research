import ConditionalPowers.ClockParamMeasurable
import ConditionalPowers.ClockEquicontinuity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Joint measurability of the actual clock expectation on the compact state
space and a bounded real time window. Fubini therefore interchanges starting
state averaging and clock time averaging, for any finite initial distribution. -/
noncomputable section
namespace ConditionalPowers.ClockAverageFubini
open MeasureTheory Measure Set Filter Topology Multiplicative
open OrdinaryStop ClockParamMeasurable ClockEquicontinuity
open ClockStateLaw ClockReachable ClockPositiveSupport JointClockSemigroup
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] [MeasurableMul₂ (Joint G)]

theorem windowExpectation_measurable
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i)
    (a : ∀ i,A i) (T : ℝ) (f : Joint G→ℝ) (hf : Measurable f) :
    Measurable (fun q : (stateSpace d U a) × (Icc (0:ℝ) T)=>
      ∫ y,f y ∂actualLaw p d hd U a (q.2:ℝ) (q.1:Joint G)) := by
  let μ := infinitePi (fun q : I×ℕ=>p q.1)
  have H := (hf.comp (bounded_clock_observation_joint_measurable d hd U a a T)).stronglyMeasurable
  let S := stateSpace d U a
  let W := Icc (0:ℝ) T
  let Ω := ∀ q : I×ℕ,A q.1
  let G' (q : (S×W)×Ω) :=
    f (endpoint d U (q.1.1:Joint G) (q.1.2:ℝ)
      _ (cutoff_spec d hd (fun i=>(q.1.2:ℝ)-delay (q.1.1:Joint G) i)) a q.2)
  have hG : StronglyMeasurable G' := H.comp_measurable
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have e (q : S×W) : (∫ z,G' (q,z) ∂μ)=
      ∫ y,f y ∂actualLaw p d hd U a (q.2:ℝ) (q.1:Joint G) := by
    apply Eq.symm
    unfold actualLaw
    exact integral_map (endpoint_measurable d U (q.1:Joint G) (q.2:ℝ) _ _ a).aemeasurable
      hf.aestronglyMeasurable
  simp_rw [← e]
  exact (hG.integral_prod_right' (ν:=μ)).measurable

theorem clockMean_fubini
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,0<d i b) (U : ∀ i,A i→G i)
    (a : ∀ i,A i) (T : ℝ) (f : Joint G→ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ x,‖f x‖≤C)
    (ν : Measure (stateSpace d U a)) [IsFiniteMeasure ν] :
    (∫ x : stateSpace d U a,clockMean p d hd U a f T (x:Joint G) ∂ν)=
      (∫ t in Icc 0 T,∫ x : stateSpace d U a,
        (∫ y,f y ∂actualLaw p d hd U a t (x:Joint G)) ∂ν)/T := by
  let S := stateSpace d U a
  let W := Icc (0:ℝ) T
  let τ : Measure W := Measure.comap Subtype.val volume
  letI : IsFiniteMeasure τ := ⟨by
    rw [show τ Set.univ=(volume.restrict (Icc 0 T)) Set.univ from by
      have H := congrArg (fun m : Measure ℝ=>m Set.univ)
        (map_comap_subtype_coe (μ:=volume) (s:=Icc (0:ℝ) T) measurableSet_Icc)
      dsimp only at H
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at H
      simpa only [preimage_univ] using H]
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let g (x : S) (t : ℝ) := ∫ y,f y ∂actualLaw p d hd U a t (x:Joint G)
  have hg (x : S) (t : ℝ) : ‖g x t‖≤C := by
    have H := norm_integral_le_of_norm_le_const
      (μ:=actualLaw p d hd U a t (x:Joint G)) (f:=f) (C:=C) (ae_of_all _ hC)
    simpa only [probReal_univ,mul_one] using H
  have hProd : Integrable (Function.uncurry (fun (x : S) (t : W)=>g x t)) (ν.prod τ) :=
    (integrable_const C).mono'
      (windowExpectation_measurable p d hd U a T f hf).aestronglyMeasurable
      (ae_of_all _ fun q=>hg q.1 q.2)
  have hSwap := integral_integral_swap hProd
  change (∫ x : S,(∫ t in Icc 0 T,g x t)/T ∂ν)=
    (∫ t in Icc 0 T,∫ x : S,g x t ∂ν)/T
  rw [integral_div]
  simp_rw [← integral_subtype_comap (μ:=volume) (s:=Icc (0:ℝ) T) measurableSet_Icc]
  exact congrArg (fun z : ℝ=>z/T) hSwap

#print axioms windowExpectation_measurable
#print axioms clockMean_fubini
end ConditionalPowers.ClockAverageFubini
