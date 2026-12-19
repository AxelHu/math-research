import ConditionalPowers.OriginalBorelCriterion
import ConditionalPowers.OriginalOpenRectangles
import ConditionalPowers.OriginalRectangleGlue
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace ConditionalPowers.OriginalFailureSet
open TransferStops FirstGoodCylinders
variable {I:Type*} [Fintype I] {A:I→Type*} [∀ i,TopologicalSpace (A i)] [∀ i,DiscreteTopology (A i)]
  [∀ i,MeasurableSpace (A i)] [∀ i,BorelSpace (A i)] [∀ i,Countable (A i)]
  {P:Type*} [MetricSpace P] [MeasurableSpace P] [BorelSpace P]
/-- This bad set refers to actual cylinder tests rather than to
measurability of conditional distributions or density witnesses. -/
def bad (μ:Measure (Addr A)) (Ω:Set (Addr A)) (test:ℕ→P→Rect A→Prop):Set P:=
  {a | ∃ n:ℕ,0<n ∧ ¬∀ᵐ x ∂μ.restrict Ω,∃ v:Rect A,rectangle v⊆Ω ∧ test n a v ∧ x∈rectangle v}
omit [MetricSpace P] [BorelSpace P] in
theorem measurable (μ:Measure (Addr A)) [SFinite μ] (Ω:Set (Addr A)) (test:ℕ→P→Rect A→Prop)
    (m:∀ n v,MeasurableSet {a|test n a v}):MeasurableSet (bad μ Ω test):=by
  classical
  let ι:={v:Rect A // rectangle v⊆Ω}
  let R:=fun i:ι=>rectangle i.val
  have mh (n:ℕ):MeasurableSet {a:P|¬∀ᵐ x ∂μ.restrict Ω,∃ i:ι,a∈{a|test n a i.val} ∧ x∈R i}:=
    OriginalBorelCriterion.cover (μ.restrict Ω) R (fun i=>(OriginalOpenRectangles.opened _).measurableSet) (fun i=>{a|test n a i.val}) (fun i=>m n i.val)
  have eq:bad μ Ω test=⋃ n:{n:ℕ // 0<n},{a:P|¬∀ᵐ x ∂μ.restrict Ω,∃ i:ι,a∈{a|test n.val a i.val} ∧ x∈R i}:=by
    ext a;simp only [bad,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨n,hn,f⟩;exact ⟨⟨n,hn⟩,fun h=>f (h.mono (by rintro x ⟨i,t,z⟩;exact ⟨i.val,i.property,t,z⟩))⟩
    · rintro ⟨⟨n,hn⟩,f⟩;exact ⟨n,hn,fun h=>f (h.mono (by rintro x ⟨v,hv,t,z⟩;exact ⟨⟨v,hv⟩,t,z⟩))⟩
  rw [eq];exact MeasurableSet.iUnion fun n=>mh n.val
omit [Fintype I] [∀ i,DiscreteTopology (A i)] [∀ i,TopologicalSpace (A i)] [∀ i,BorelSpace (A i)] [∀ i,Countable (A i)] [MetricSpace P] [MeasurableSpace P] [BorelSpace P] in
theorem good_iff (μ:Measure (Addr A)) (Ω:Set (Addr A)) (test:ℕ→P→Rect A→Prop) (a:P):
    a∉bad μ Ω test ↔ ∀ n:ℕ,0<n → ∃ V:Set (Rect A),(∀ v∈V,rectangle v⊆Ω) ∧
      (∀ᵐ x ∂μ.restrict Ω,x∈⋃ v∈V,rectangle v) ∧ ∀ v∈V,test n a v:=by
  classical
  constructor
  · intro ha n hn
    have all:∀ᵐ x ∂μ.restrict Ω,∃ v:Rect A,rectangle v⊆Ω ∧ test n a v ∧ x∈rectangle v:=not_not.mp (fun h=>ha ⟨n,hn,h⟩)
    refine ⟨{v|rectangle v⊆Ω ∧ test n a v},fun _ hi=>hi.1,?_,fun _ hi=>hi.2⟩
    exact all.mono (by rintro x ⟨v,sub,ts,xv⟩;exact mem_iUnion₂.mpr ⟨v,⟨sub,ts⟩,xv⟩)
  · rintro all ⟨n,hn,fail⟩
    obtain ⟨V,sub,cover,ts⟩:=all n hn
    exact fail (cover.mono (by intro x hx;obtain ⟨v,hv,hx⟩:=mem_iUnion₂.mp hx;exact ⟨v,sub v hv,ts v hv,hx⟩))
omit [∀ i,BorelSpace (A i)] [∀ i,Countable (A i)] in
theorem local_success [SecondCountableTopology (P×Addr A)] (μ:Measure (Addr A)) [SFinite μ] (ν:Measure P)
    (Ω:Set (Addr A)) (test:ℕ→P→Rect A→Prop)
    (good:∀ᵐ z ∂ν.prod (μ.restrict Ω),∃ (U:Set P) (v:Rect A),IsOpen U ∧ z.1∈U ∧ z.2∈rectangle v ∧
      rectangle v⊆Ω ∧ ∀ n:ℕ,0<n → ∀ᵐ a ∂ν.restrict U,test n a v):
    ∀ᵐ a ∂ν,a∉bad μ Ω test:=by
  let J:={z:Set P×Rect A // IsOpen z.1 ∧ rectangle z.2⊆Ω ∧ ∀ n:ℕ,0<n → ∀ᵐ a ∂ν.restrict z.1,test n a z.2}
  let U:=fun j:J=>j.val.1
  let v:=fun j:J=>j.val.2
  have all:∀ᵐ z ∂ν.prod (μ.restrict Ω),∃ j:J,z.1∈U j ∧ z.2∈rectangle (v j):=good.mono (by rintro z ⟨P',w,o,hp,hw,s,t⟩;exact ⟨⟨(P',w),o,s,t⟩,hp,hw⟩)
  obtain ⟨S,sc,cover⟩:=OriginalOpenRectangles.countable_cover (ν.prod (μ.restrict Ω)) U (fun j=>j.property.1) v all
  letI:Countable S:=sc.to_subtype
  have full:∀ᵐ z ∂ν.prod (μ.restrict Ω),∃ j:S,z.1∈U j.val ∧ z.2∈rectangle (v j.val):=cover.mono (by rintro z ⟨i,hi,hA,hv⟩;exact ⟨⟨i,hi⟩,hA,hv⟩)
  exact (OriginalRectangleGlue.cover ν μ Ω (fun i:S=>U i.val) (fun i=>i.val.property.1.measurableSet) (fun i=>v i.val)
    rectangle (fun i=>i.val.property.2.1) full test (fun n hn i=>i.val.property.2.2 n hn)).mono (fun a h=>(good_iff μ Ω test a).mpr h)
omit [BorelSpace P] in
/-- Use Frostman's lemma only for the measurable remainder. The test
against arbitrary probability measures is a consequence of local
success, not an assumed dimension estimate for the bad locus. -/
theorem remainder (B E:Set P) (mb:MeasurableSet B) (me:MeasurableSet E) (d:ℕ)
    (frostman:∀ K:Set P,MeasurableSet K → (d:ℝ≥0∞)<dimH K → ∃ (ν:Measure P),IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν,a∈K) ∧ ∃ c γ:ℝ,0<γ ∧ ∀ a r,0<r → r≤1 → ν.real (Metric.ball a r)≤c*r^((d:ℝ)+γ))
    (pass:∀ (ν:Measure P) [IsProbabilityMeasure ν],(∀ᵐ a ∂ν,a∉E) →
      ∀ c γ:ℝ,0<γ → (∀ a r,0<r → r≤1 → ν.real (Metric.ball a r)≤c*r^((d:ℝ)+γ)) → ∀ᵐ a ∂ν,a∉B):
    dimH (B\E)≤(d:ℝ≥0∞):=by
  by_contra! lt
  obtain ⟨ν,prob,carried,c,γ,hγ,cap⟩:=frostman (B\E) (mb.diff me) lt
  letI:=prob
  have good:=pass ν (carried.mono (fun _ h=>h.2)) c γ hγ cap
  obtain ⟨a,ha,g⟩:=(carried.and good).exists
  exact g ha.1
#print axioms measurable
#print axioms good_iff
#print axioms local_success
#print axioms remainder
end ConditionalPowers.OriginalFailureSet
