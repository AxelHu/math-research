import ConditionalPowers.OriginalParameterTransfer
import ConditionalPowers.OriginalOpenRectangles
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalPointTransfer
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
theorem localized {U:Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology (U×Addr A)] {k : ℕ} (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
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
    (t r:ℝ):
    let E := fun x : Addr A=>fun i=>code i (x i)
    let μ := addressLaw p
    let Ω := E ⁻¹' O
    let ξ := (μ.map E).restrict O
    let ρ := ξ.map G
    (∀ᵐ z ∂ρ,z∈K) → exactLocal (μ.map E) r → exactLocal ρ t →
    (∀ᵐ z ∂ν.prod (μ.restrict Ω),∃ (A':Set U) (v:Rect A),IsOpen A' ∧ z.1∈A' ∧ z.2∈rectangle v ∧
       rectangle v⊆Ω ∧ (∀ δ:ℝ,0<δ → ∀ᵐ a ∂ν.restrict A',Test p S code v ((f a)∘G) d pad hb hlo φ δ)) →
    ∀ᵐ a ∂ν,
      (∃ V:Set (Rect A),ρ.map (f a)=Measure.sum (fun w:{w:Sync A // First V w}=>
        (μ.restrict (fibre w.val)).map ((f a) ∘G∘E)) ∧
           ∀ w:{w:Sync A // First V w},Regular ((μ.restrict (fibre w.val)).map ((f a)∘G∘E))) ∧
      ∀ᵐ y ∂ρ.map (f a),exactLocal (condDistrib id (f a) ρ y) (t-k) ∧ exactLocal (condDistrib id ((f a)∘G) ξ y) (r-k):=by
  classical
  intro E μ Ω ξ ρ carried he hρ good
  let J:={z:Set U×Rect A // IsOpen z.1 ∧ rectangle z.2⊆Ω ∧
      (∀ δ:ℝ,0<δ → ∀ᵐ a ∂ν.restrict z.1,Test p S code z.2 ((f a)∘G) d pad hb hlo φ δ)}
  let A':=fun z:J=>z.val.1
  let w:=fun z:J=>z.val.2
  have all:∀ᵐ z ∂ν.prod (μ.restrict Ω),∃ j:J,z.1∈A' j ∧ z.2∈rectangle (w j):=good.mono (by
    rintro z ⟨U',v,op,hA,hv,sub,tests⟩;exact ⟨⟨(U',v),op,sub,tests⟩,hA,hv⟩)
  obtain ⟨T',ct,cover⟩:=OriginalOpenRectangles.countable_cover (ν.prod (μ.restrict Ω)) A' (fun j=>j.property.1) w all
  letI:Countable T':=ct.to_subtype
  apply OriginalParameterTransfer.localized p d pad D b B hD hb hB hd hlo code hdiam S hs hcontract rec G hG O hO hLG
    ν f hf K hK lip φ one t r (fun j:T'=>A' j.val) (fun j=>j.val.property.1.measurableSet) (fun j=>w j.val) carried he hρ
    (fun j=>j.val.property.2.1) _ (fun j=>j.val.property.2.2)
  exact cover.mono (by rintro z ⟨j,hj,ha,hv⟩;exact ⟨⟨j,hj⟩,ha,hv⟩)
#print axioms localized
end ConditionalPowers.OriginalPointTransfer
