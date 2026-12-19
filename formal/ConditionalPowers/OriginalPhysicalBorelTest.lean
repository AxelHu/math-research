import ConditionalPowers.OriginalBorelCriterion
import ConditionalPowers.OriginalWordCost
import ConditionalPowers.PhysicalSimilarityCriterion
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalPhysicalBorelTest
open OrdinaryStop TransferStops FirstGoodCylinders BernoulliPrepend PhysicalSimilarityCriterion PhysicalBandDensity BandDeletion CylinderGain BernoulliBands PrefixSimilarity
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*} [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
    [∀ i,MeasurableSingletonClass (A i)] [∀ i,MeasurableSpace (T i)]
    {U V:Type*} [MeasurableSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
/-- The successful original cylinder-test set is measurable for each
actual source rectangle, without requiring analytic or globally
continuous maps away from this rectangle. -/
theorem test (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (S:∀ i,A i→T i→T i) (ms:∀ i a,Measurable (S i a))
    (code:∀ i,(ℕ→A i)→T i) (mc:∀ i,Measurable (code i))
    (v:Rect A) (f:U×(∀ i,T i)→V) (mf:Measurable f) (d:∀ i,A i→ℝ) (pad:∀ i,A i)
    {b:ℝ} (hb:0<b) (hd:∀ i a,b≤d i a) (φ:SchwartzMap V ℝ) (δ:ℝ):
    MeasurableSet {a:U | Test p S code v (fun x=>f (a,x)) d pad hb hd φ δ}:=by
  classical
  let μ:=addressLaw p
  let ξ:=μ.map (fun z:Addr A=>fun i=>code i (z i))
  letI : IsProbabilityMeasure ξ:=Measure.isProbabilityMeasure_map (show Measurable (fun z:Addr A=>fun i=>code i (z i)) from measurable_pi_lambda _ (fun i=>(mc i).comp (measurable_pi_apply i))).aemeasurable
  let N:=fun (n:ℕ) (u:ℚ) (_:I)=>⌈time n (u:ℝ)/b⌉₊
  let hN:=fun (n:ℕ) (u:ℚ)=>horizon hb d hd (time n (u:ℝ))
  let R:=fun (n:ℕ) (u:ℚ)=>read d (fun _=>time n (u:ℝ)) (N n u) (hN n u) pad
  let m:=fun n u (w:Words A (N n u))=>μ ((R n u) ⁻¹' {w}∩rectangle v)
  let cost:=fun n u (a:U)=>∑ w:Words A (N n u),m n u w*bandNorm (delta φ ((2:ℝ)^n)) (ξ.map ((fun x=>f (a,x)) ∘ gword S (N n u) pad w))
  have meas_g (n:ℕ) (u:ℚ) (w:Words A (N n u)):Measurable (gword S (N n u) pad w):=by
    apply measurable_pi_lambda;intro i
    apply Measurable.comp _ (measurable_pi_apply i)
    change Measurable (PrefixSimilarity.iterate (S i) (w i).1.val (complete (N n u) pad w i))
    generalize (w i).1.val=l
    generalize complete (N n u) pad w i=seq
    induction l generalizing seq with
    | zero=>exact measurable_id
    | succ l ih=>exact (ms _ _).comp (ih _)
  obtain ⟨_,_,ker⟩:=OriginalWordCost.kernel φ
  apply OriginalBorelCriterion.test cost _ (fun L=>∀ u∈L,0<(u:ℝ) ∧ (u:ℝ)<1/2 ∧ (u:ℝ)<δ)
  intro n u
  exact (OriginalWordCost.words μ (R n u) (measurable_read _ _ _ _ _) (rectangle v) ξ f mf _ (ker _ (by positivity:0<(2:ℝ)^n)).1 _ (meas_g n u)).2.2.1
#print axioms test
end ConditionalPowers.OriginalPhysicalBorelTest
