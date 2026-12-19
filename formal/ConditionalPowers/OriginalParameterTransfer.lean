import ConditionalPowers.OriginalTransferStatement
import ConditionalPowers.OriginalRectangleGlue
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalParameterTransfer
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

/-- Glue the actual localized rational tests across countably many parameter patches and source cylinders into both conditional dimensions and a sum of regular cylinder laws. -/
theorem localized {U ι:Type*} [MeasurableSpace U] [Countable ι] {k : ℕ} (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D b B : ℝ) (hD : 0<D) (hb : 0<b) (hB : 0≤B)
    (hd : ∀ i a,d i a≤D) (hlo : ∀ i a,b≤d i a) (code : ∀ i,(ℕ→A i)→T i)
    (hdiam : ∀ i x y, dist (code i x) (code i y) ≤ B)
    (S : ∀ i,A i→T i→T i) (hs : ∀ i a, Measurable (S i a))
    (hcontract : ∀ i a x y, dist (S i a x) (S i a y) ≤ Real.exp (-d i a)*dist x y)
    (rec : ∀ i x, code i x = S i (x 0) (code i (fun j=>x (j+1))))
    (G : (∀ i,T i)→X) (hG : Measurable G) (O : Set (∀ i,T i)) (hO : IsOpen O) (hLG : LocallyLipschitzOn O G)
    (ν:Measure U) (f:U→X→EuclideanSpace ℝ (Fin k)) (hf:∀ a,Measurable (f a))
    (K:Set X) (hK:IsOpen K) (lip:∀ a,LocallyLipschitzOn K (f a))
    (φ:SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ) (one:∫ x,φ x=1)
    (t r:ℝ) (patch:ι→Set U) (mp:∀ j,MeasurableSet (patch j)) (rect:ι→Rect A):
    let E := fun x : Addr A=>fun i=>code i (x i)
    let μ := addressLaw p
    let Ω := E ⁻¹' O
    let ξ := (μ.map E).restrict O
    let ρ := ξ.map G
    (∀ᵐ z ∂ρ,z∈K) → exactLocal (μ.map E) r → exactLocal ρ t →
    (∀ j,rectangle (rect j)⊆Ω) →
    (∀ᵐ z ∂ν.prod (μ.restrict Ω),∃ j,z.1∈patch j ∧ z.2∈rectangle (rect j)) →
    (∀ j,∀ δ:ℝ,0<δ → ∀ᵐ a ∂ν.restrict (patch j),Test p S code (rect j) ((f a) ∘ G) d pad hb hlo φ δ) →
    ∀ᵐ a ∂ν,
      (∃ V:Set (Rect A),ρ.map (f a)=Measure.sum (fun w:{w:Sync A // First V w}=>
        (μ.restrict (fibre w.val)).map ((f a) ∘G∘E)) ∧
           ∀ w:{w:Sync A // First V w},Regular ((μ.restrict (fibre w.val)).map ((f a)∘G∘E))) ∧
      ∀ᵐ y ∂ρ.map (f a),exactLocal (condDistrib id (f a) ρ y) (t-k) ∧ exactLocal (condDistrib id ((f a)∘G) ξ y) (r-k):=by
  classical
  intro E μ Ω ξ ρ carried hμ hρ sub full localTests
  let pred:=fun (n:ℕ) (a:U) (v:Rect A)=>Test p S code v ((f a)∘G) d pad hb hlo φ (1/(n:ℝ))
  have test (n:ℕ) (hn:0<n) (j:ι):∀ᵐ a ∂ν.restrict (patch j),pred n a (rect j):=localTests j _ (by positivity)
  filter_upwards [OriginalRectangleGlue.cover ν μ Ω patch mp rect rectangle sub full pred test] with a good
  exact OriginalTransferStatement.lemma_five_one p d pad D b B hD hb hB hd hlo code hdiam S hs hcontract rec G hG O hO hLG (f a) (hf a) K hK (lip a) φ one t r carried hμ hρ good
#print axioms localized
end ConditionalPowers.OriginalParameterTransfer
