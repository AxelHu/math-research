import ConditionalPowers.PhysicalSimilarityCriterion
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalTransferStatement
open OrdinaryStop TransferStops FirstGoodCylinders QuantifiedCylinders BernoulliPrepend PhysicalSimilarityCriterion
  PhysicalBandDensity FibreMeasure
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Nonempty (A i)] [∀ i,Fintype (A i)] [∀ i,TopologicalSpace (A i)]
  [∀ i,DiscreteTopology (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,BorelSpace (A i)]
  {T : I→Type*} [∀ i,MetricSpace (T i)] [∀ i,MeasurableSpace (T i)]
  [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)] [∀ i,Nonempty (T i)]
  [StandardBorelSpace (∀ i,T i)] [HasBesicovitchCovering (∀ i,T i)]
  {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [Nonempty X] [SecondCountableTopology X] [HasBesicovitchCovering X]

/-- The complete original transfer from the rational finite-list test applied
to the unrestricted geometric law after each actual word similarity.
This is independent of the proof that strict projection/graph parameters pass
the test. In particular the assertion has no positivity-of-rank assumption,
no assumed conditional densities, no global Lipschitz extension constants,
and permits different prefix families at each reciprocal exponent. -/
theorem lemma_five_one {k : ℕ} (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D b B : ℝ) (hD : 0<D) (hb : 0<b) (hB : 0≤B)
    (hd : ∀ i a,d i a≤D) (hlo : ∀ i a,b≤d i a) (code : ∀ i,(ℕ→A i)→T i)
    (hdiam : ∀ i x y, dist (code i x) (code i y) ≤ B)
    (S : ∀ i,A i→T i→T i) (hs : ∀ i a, Measurable (S i a))
    (hcontract : ∀ i a x y, dist (S i a x) (S i a y) ≤ Real.exp (-d i a)*dist x y)
    (rec : ∀ i x, code i x = S i (x 0) (code i (fun j=>x (j+1))))
    (G : (∀ i,T i)→X) (hG : Measurable G) (O : Set (∀ i,T i)) (hO : IsOpen O) (hLG : LocallyLipschitzOn O G)
    (f : X→EuclideanSpace ℝ (Fin k)) (hf : Measurable f) (U : Set X) (hU : IsOpen U) (hLf : LocallyLipschitzOn U f)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ) (hone : ∫ x,φ x=1) (t r : ℝ) :
    let E := fun x : Addr A=>fun i=>code i (x i)
    let μ := addressLaw p
    let Ω := E ⁻¹' O
    let ξ := (μ.map E).restrict O
    let ρ := ξ.map G
    let F := f ∘ G ∘ E
    (∀ᵐ z ∂ρ,z∈U) → exactLocal (μ.map E) r → exactLocal ρ t →
    (∀ a : ℕ, 0<a → ∃ P : Set (Rect A), (∀ v∈P,rectangle v⊆Ω) ∧
      (∀ᵐ x ∂μ.restrict Ω,x∈⋃ v∈P,rectangle v) ∧
      ∀ v∈P, Test p S code v (f ∘ G) d pad hb hlo φ (1/(a:ℝ))) →
    (∃ P : Set (Rect A), ρ.map f = Measure.sum (fun w:{w:Sync A // First P w} =>
      (μ.restrict (fibre w.val)).map F) ∧ ∀ w:{w:Sync A // First P w}, Regular ((μ.restrict (fibre w.val)).map F)) ∧
    (∀ᵐ y ∂ρ.map f, exactLocal (condDistrib id f ρ y) (t-k) ∧
      exactLocal (condDistrib id (f ∘ G) ξ y) (r-k)) := by
  classical
  intro E μ Ω ξ ρ F hUfull hμ hρ H
  have hstep (i : I) (x y : ℕ→A i) (he : x 0=y 0) : dist (code i x) (code i y) ≤
      Real.exp (-d i (x 0))*dist (code i (fun j=>x (j+1))) (code i (fun j=>y (j+1))) := by
    calc
      _ = dist (S i (x 0) (code i (fun j=>x (j+1)))) (S i (x 0) (code i (fun j=>y (j+1)))) := by
        rw [←rec i x,he,←rec i y]
      _ ≤ _ := hcontract _ _ _ _
  apply OriginalCylinderTransfer.transfer p d pad D b B hD hb hB hd hlo code hdiam hstep G hG O hO hLG
    f hf U hU hLf φ hone t r hUfull hμ hρ
  intro a ha
  obtain ⟨P,h1,h2,h3⟩ := H a ha
  refine ⟨P,h1,h2,fun v hv=>?_⟩
  exact from_test p S hs code
    (fun i=>(CompactCodedWords.continuous_code (d i) (code i) B b hB hb (hlo i) (hdiam i) (hstep i)).measurable)
    rec v (f ∘ G) (hf.comp hG) d pad hb hlo φ _ (h3 v hv)

#print axioms lemma_five_one
end ConditionalPowers.OriginalTransferStatement
