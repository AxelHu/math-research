import ConditionalPowers.OriginalStrictPairTest
import ConditionalPowers.OriginalSchubertPairs
import ConditionalPowers.OriginalChartStrictness
import ConditionalPowers.OriginalFailureSet
import ConditionalPowers.OriginalPhysicalBorelTest
import ConditionalPowers.OriginalParameterMeasurability
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalChartExceptionalTest
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedActiveCells StoppedCellWeights
  StoppedFloorCells StoppedDoubleDeletion BandDeletion LocalizedTail UnitAddTorus TorusChart TorusCell
  PowerExpansion DyadicEnergy GeometricMixtureDecay FixedKernelFrame TransverseParameterChart
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,FiniteDimensional ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

local instance kernelComplete {k:ℕ} (P:F→L[ℝ]Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

open Real PhysicalJointRows
open RawBoundedMatrixChart

open Function WindowCell WindowLayer WindowIteration BandDeletion
variable {Z Y:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

open PhysicalSimilarityCriterion RealStopGeometry FirstGoodCylinders

/-- Ordinary matrix-chart part of the nonlinear projection theorem. Outside
the actual rounded Schubert rank obstruction and the smaller Frostman
remainder, every reciprocal exponent passes Lemma 5.1 on actual whole
source prefixes. No local test, transverse matrix law, or dimension
bound on any individual rank locus is a premise. -/
theorem tests {ι:Type*} [Countable ι] {b k q : ℕ} [∀ i,TopologicalSpace (Letters i)] [∀ i,DiscreteTopology (Letters i)] [∀ i,BorelSpace (Letters i)] (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (e : (∀ i,T i)≃L[ℝ] F)

    [MeasurableSpace (F→L[ℝ]Target k)] [BorelSpace (F→L[ℝ]Target k)]
    (hdim:k<Module.finrank ℝ F) (hq:1≤q) (hqb:q≤b)
    (H:Z→L[ℝ]Target k) (T':Z→L[ℝ]Y) (coord:∀ w,H w=0 → T' w=0 → w=0)
    (C:TubeGridLabels.E b→L[ℝ](Y→L[ℝ]Target k)) (hC:Surjective C)

    (G:(∀ i,T i)→Z) (mG:Measurable G) (U:Set (∀ i,T i)) (oU:IsOpen U) (analytic:AnalyticOnNhd ℝ G U)
    (coded:Continuous (RealStopGeometry.eval code)) (upper:∀ y∈U,Module.finrank ℝ (fderiv ℝ G y).range≤q+k)
    (max':∃ x∈U,Module.finrank ℝ (fderiv ℝ G x).range=q+k) (V:ι→Submodule ℝ (∀ i,T i)) (whole:ι) (all:V whole=⊤)
    (h:ι→ℝ) (hw:h whole=0) (pos:∀ i,i≠whole → 0<h i) (t:ℝ)
    (source:∀ i,∃ x∈U,t≤OriginalAnalyticRankTests.rankOn G (V i) x+h i)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp e.toContinuousLinearMap)))
    (hscJ:LowerSemicontinuous fun z:(F→L[ℝ]Target k)×Metric.sphere (0:F) 1=>
      joint ((join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)).comp e.toContinuousLinearMap))

    (hi:∀ P B,B∈closure (NormalizedWordOperator.frames L d pad) → dim (P.comp B)=dim P)
    (hj:∀ P B,B∈closure (NormalizedWordOperator.frames L d pad) → joint (P.comp B)=joint P)
    (low:∀ M i,dim M≤OriginalChartStrictness.rk M (V i)+h i)
    (minD:∀ M,∃ i,dim M=OriginalChartStrictness.rk M (V i)+h i)
    (minJ:∀ M,∃ i,joint M=OriginalChartStrictness.rk M (V i)+h i)
    (frostman:∀ K:Set (TubeGridLabels.E b),MeasurableSet K → ((b-q:ℕ):ℝ≥0∞)<dimH K → ∃ (ν:Measure (TubeGridLabels.E b)),IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν,a∈K) ∧ ∃ c γ:ℝ,0<γ ∧ ∀ a r,0<r → r≤1 → ν.real (ball a r)≤c*r^(((b-q:ℕ):ℝ)+γ)):
    let E':=RealStopGeometry.eval code
    let ξ:=(addressLaw p).map E'
    let Q:=fun a:TubeGridLabels.E b=>H+(C a).comp T'
    let φ:=Classical.choose (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
    let test:=fun n:ℕ=>fun (a:TubeGridLabels.E b) v=>Test p (fun i l y=>b' i l+L i l y) code v (fun y=>Q a (G y)) d pad hmin hd φ (1/(n:ℝ))
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    (∀ f:(∀ i,T i)→ℝ,AnalyticOnNhd ℝ f U → (∃ z∈U,f z≠0) → ∀ᵐ x ∂ξ.restrict U,f x≠0) →
    ∃ (W:ι→Submodule ℝ Z) (L':Set (ι×ℕ)) (R:Set (TubeGridLabels.E b)),
      let Bad:=⋃ l:L',{a:TubeGridLabels.E b|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}
      (∀ i,t≤Module.finrank ℝ (W i)+h i) ∧
      (∀ l∈L',l.2<k ∧ l.2≤Module.finrank ℝ (W l.1) ∧ (l.2:ℝ)+h l.1≤k) ∧
      (∀ l:L',dimH {a:TubeGridLabels.E b|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}≤
        ((b-(k-l.val.2)*(Module.finrank ℝ (W l.val.1)-l.val.2):ℕ):ℝ≥0∞)) ∧
      MeasurableSet Bad ∧ MeasurableSet R ∧ dimH Bad≤((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧ dimH R≤((b-q:ℕ):ℝ≥0∞) ∧
      ∀ a∉Bad∪R,∀ n:ℕ,0<n → ∃ Vs:Set (Rect Letters),(∀ v∈Vs,rectangle v⊆E' ⁻¹' U) ∧
        (∀ᵐ x ∂(addressLaw p).restrict (E' ⁻¹' U),x∈⋃ v∈Vs,rectangle v) ∧ ∀ v∈Vs,test n a v:=by
  classical
  intro E' ξ Q φ test grid gridJ zero
  let μ:=addressLaw p
  let Ω:=E' ⁻¹' U
  obtain ⟨W,L',cost,valid,meas,each,bound,pairs⟩:=OriginalSchubertPairs.pairs μ E' coded U oU zero G analytic H T' coord C hC V whole h hw pos t source (q+k) upper max'
  let Ebad:=⋃ l:L',{a:TubeGridLabels.E b|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}
  let B:=OriginalFailureSet.bad μ Ω test
  have ky:Module.finrank ℝ (Target k)=k:=by simp [Target]
  have by':Module.finrank ℝ (TubeGridLabels.E b)=b:=by simp [TubeGridLabels.E]
  rw [ky] at valid each bound pairs
  rw [by'] at each bound
  have cq:Continuous Q:=continuous_const.add (C.continuous.clm_comp continuous_const)
  have jmeas:=OriginalParameterMeasurability.joint Q cq G mG
  have bm:MeasurableSet B:=OriginalFailureSet.measurable μ Ω test (fun n v=>OriginalPhysicalBorelTest.test p (fun i l y=>b' i l+L i l y)
    (fun i l=>measurable_const.add (L i l).continuous.measurable) code hE v _ jmeas d pad hmin hd φ (1/(n:ℝ)))
  refine ⟨W,L',B\Ebad,cost,valid,each,meas,bm.diff meas,bound,?_,?_⟩
  · apply OriginalFailureSet.remainder B Ebad bm meas (b-q) frostman
    intro ν _ good c γ hγ cap
    apply OriginalFailureSet.local_success μ ν Ω test
    filter_upwards [pairs ν good] with z hz
    let P:=(Q z.1).comp (fderiv ℝ G (E' z.2))
    obtain ⟨full,gain⟩:=OriginalChartStrictness.strict e P hz.2.2.1 V whole all h hw hz.2.2.2 dim joint low minD minJ
    have smooth:ContDiffOn ℝ 2 G U:=analytic.contDiffOn oU.uniqueDiffOn
    obtain ⟨A',v,o,inA,inV,sub,tests⟩:=OriginalStrictPairTest.at_pair hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr e hdim hq hqb H T' coord C hC z.1 z.2 G mG U oU smooth coded hz.1 upper hz.2.1 hz.2.2.1 (γ/4) (by positivity) dim joint hsc hscJ hi hj ν c γ (by linarith) cap grid gridJ full gain
    exact ⟨A',v,o,inA,inV,sub,fun n hn=>tests _ (by positivity:0<1/(n:ℝ))⟩
  · intro a ha;apply (OriginalFailureSet.good_iff μ Ω test a).mp
    exact fun h=>ha (or_iff_not_imp_left.mpr (fun ne=>⟨h,ne⟩))
#print axioms tests
end ConditionalPowers.OriginalChartExceptionalTest
