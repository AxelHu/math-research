import ConditionalPowers.RealStopGeometry
import ConditionalPowers.OriginalCylinderTransfer
import ConditionalPowers.PhysicalSimilarityCriterion
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalEmptyTransfer
open OrdinaryStop TransferStops BernoulliPrepend FirstGoodCylinders PhysicalSimilarityCriterion PhysicalBandDensity
/-- Glue local assertions about the *same* empty prefix: the exceptional
sets can vary by parameter patch. Second countability extracts an
honest countable subcover before any null sets are combined. -/
theorem glue {P:Type*} [TopologicalSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P] (ν:Measure P)
    (Q:P→Prop) (available:∀ᵐ a ∂ν,∃ U:Set P,IsOpen U ∧ a∈U ∧ ∀ᵐ b ∂ν.restrict U,Q b):∀ᵐ a ∂ν,Q a:=by
  classical
  let J:={U:Set P // IsOpen U ∧ ∀ᵐ b ∂ν.restrict U,Q b}
  let U:=fun j:J=>j.val
  obtain ⟨S,sc,eq⟩:=TopologicalSpace.isOpen_iUnion_countable U (fun j=>j.property.1)
  letI:Countable S:=sc.to_subtype
  have pass (i:S):∀ᵐ a ∂ν,a∈U i.val → Q a:=(ae_restrict_iff' i.val.property.1.measurableSet).mp i.val.property.2
  filter_upwards [ae_all_iff.mpr pass,available] with a g h
  obtain ⟨V,o,mem,v⟩:=h
  have full:a∈⋃ j,U j:=mem_iUnion.mpr ⟨⟨V,o,v⟩,mem⟩
  rw [←eq] at full
  obtain ⟨j,hj,m⟩:=mem_iUnion₂.mp full
  exact g ⟨j,hj⟩ m
variable {I:Type*} [Fintype I] [DecidableEq I] {A:I→Type*} [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
    [∀ i,TopologicalSpace (A i)] [∀ i,DiscreteTopology (A i)] [∀ i,BorelSpace (A i)] {T:I→Type*} [∀ i,MeasurableSpace (T i)]
/-- The real radial low-pass selected by the affine parameter argument
gives one regular density of the entire pushforward from one gain. -/
theorem real {k:ℕ} (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (d:∀ i,A i→ℝ) (pad:∀ i,A i)
    (D b:ℝ) (hD:0<D) (hb:0<b) (hd:∀ i a,d i a≤D) (hlo:∀ i a,b≤d i a) (code:∀ i,(ℕ→A i)→T i) (hE:∀ i,Measurable (code i))
    (S:∀ i,A i→T i→T i) (hs:∀ i a,Measurable (S i a)) (rec:∀ i x,code i x=S i (x 0) (code i (fun j=>x (j+1))))
    (f:(∀ i,T i)→EuclideanSpace ℝ (Fin k)) (hf:Measurable f) (φ:SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ)
    (hone:∫ x,φ x=1) (δ:ℝ) (pass:Test p S code (fun _=>[]) f d pad hb hlo φ δ):
    Regular (((addressLaw p).map (RealStopGeometry.eval code)).map f):=by
  have hme:Measurable (RealStopGeometry.eval code):=measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  rw [Measure.map_map hf hme]
  apply OriginalCylinderTransfer.empty_prefix p d pad D hD hd _ (hf.comp hme) φ hone δ
  exact from_test p S hs code hE rec _ f hf d pad hb hlo φ δ pass
#print axioms glue
#print axioms real
end ConditionalPowers.OriginalEmptyTransfer
