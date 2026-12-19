import ConditionalPowers.StoppedGeometryInputs
import Mathlib.Tactic
noncomputable section
open MeasureTheory
namespace ConditionalPowers.AffineJointMeasurable
variable {I X F V W : Type*} [MeasurableSpace I] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] in
theorem eval_cont (P : F→L[ℝ]V) (U : W→L[ℝ](F→L[ℝ]V)) (m : ℝ) :
    Continuous (fun t:W×F=>(P+m • U t.1) t.2) := by
  fun_prop

theorem shift_meas (m : ℝ) (b : I→F) (hb : Measurable b) (v : I→X→F) (hv : Measurable (Function.uncurry v)) :
    Measurable (fun t:I×X=>b t.1+m • v t.1 t.2) := by
  have a : Measurable (fun t:I×X=>b t.1) := hb.comp measurable_fst
  have v' : Measurable (fun t:I×X=>v t.1 t.2) := hv
  exact a.add (v'.const_smul m)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [BorelSpace F] [SecondCountableTopology F] [NormedAddCommGroup W] [NormedSpace ℝ W] [BorelSpace W] [SecondCountableTopology W] in
theorem pair_meas (f : I×X→F) (hf : Measurable f) :
    Measurable (fun t:W×(I×X)=>(t.1,f t.2)) := by
  have a : Measurable (fun t:W×(I×X)=>t.1) := measurable_fst
  have b : Measurable (fun t:W×(I×X)=>f t.2) := hf.comp measurable_snd
  exact a.prodMk b

omit [SecondCountableTopology W] in
theorem joint (P : F→L[ℝ]V) (U : W→L[ℝ](F→L[ℝ]V)) (m : ℝ)
    (b : I→F) (hb : Measurable b) (v : I→X→F) (hv : Measurable (Function.uncurry v)) :
    Measurable (fun t : W×(I×X)=>(P+m • U t.1) (b t.2.1 +m • v t.2.1 t.2.2)) := by
  let f := fun t:I×X=>b t.1+m • v t.1 t.2
  have hf : Measurable f := shift_meas m b hb v hv
  let c := fun t:W×F=>(P+m • U t.1) t.2
  let e := fun t:W×(I×X)=>(t.1,f t.2)
  have hc : Measurable c := (eval_cont P U m).measurable
  have he : Measurable e := pair_meas (W:=W) f hf
  change Measurable (c ∘ e)
  exact Measurable.comp hc he
#print axioms joint
end ConditionalPowers.AffineJointMeasurable
