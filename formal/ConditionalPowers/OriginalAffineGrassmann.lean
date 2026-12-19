import ConditionalPowers.OriginalAffineChartLaw
import ConditionalPowers.OriginalGlobalProjection
import ConditionalPowers.OriginalPlaneRegular
import ConditionalPowers.OriginalAffineEmptyTest
import ConditionalPowers.OriginalEmptyTransfer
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
namespace ConditionalPowers.OriginalAffineGrassmann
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
variable {Z Y:Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace (Z→L[ℝ]Z)] [BorelSpace (Z→L[ℝ]Z)]

open PhysicalSimilarityCriterion RealStopGeometry FirstGoodCylinders

/-- Affine assertion on all actual k-planes outside the stated global
Schubert and smaller Borel exceptions: the entire projected probability
has an L¹, L¹⁺ε density with an L¹ power translation modulus. -/
theorem law {ι:Type*} [Countable ι] {m k q : ℕ} [∀ i,TopologicalSpace (Letters i)] [∀ i,DiscreteTopology (Letters i)] [∀ i,BorelSpace (Letters i)] (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (e : (∀ i,T i)≃L[ℝ] F)

    [MeasurableSpace (F→L[ℝ]Target k)] [BorelSpace (F→L[ℝ]Target k)]
    (hdim:k<Module.finrank ℝ F) (hq:1≤q) (hqb:q≤k*(m-k)) (basis:Module.Basis (Fin m) ℝ Z)
    (G₀:(∀ i,T i)→L[ℝ]Z) (c₀:Z) (rank:Module.finrank ℝ G₀.range=q+k)
    (V:ι→Submodule ℝ (∀ i,T i)) (whole:ι) (all:V whole=⊤) (h:ι→ℝ) (hw:h whole=0)
    (pos:∀ i,i≠whole → 0<h i) (t:ℝ) (source:∀ i,t≤Module.finrank ℝ (G₀.comp (V i).subtypeL).range+h i)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp e.toContinuousLinearMap)))
    (hscJ:LowerSemicontinuous fun z:(F→L[ℝ]Target k)×Metric.sphere (0:F) 1=>
      joint ((join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)).comp e.toContinuousLinearMap))

    (hi:∀ P B,B∈closure (NormalizedWordOperator.frames L d pad) → dim (P.comp B)=dim P)
    (hj:∀ P B,B∈closure (NormalizedWordOperator.frames L d pad) → joint (P.comp B)=joint P)
    (low:∀ M i,dim M≤OriginalChartStrictness.rk M (V i)+h i)
    (minD:∀ M,∃ i,dim M=OriginalChartStrictness.rk M (V i)+h i)
    (minJ:∀ M,∃ i,joint M=OriginalChartStrictness.rk M (V i)+h i)
    (frostman:∀ K:Set (TubeGridLabels.E (k*(m-k))),MeasurableSet K → ((k*(m-k)-q:ℕ):ℝ≥0∞)<dimH K → ∃ (ν:Measure (TubeGridLabels.E (k*(m-k)))),IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν,a∈K) ∧ ∃ c γ:ℝ,0<γ ∧ ∀ a r,0<r → r≤1 → ν.real (ball a r)≤c*r^(((k*(m-k)-q:ℕ):ℝ)+γ)):
    let E':=RealStopGeometry.eval code
    let ξ:=(addressLaw p).map E'
    let ρ:=ξ.map (fun x=>c₀+G₀ x)
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    ∃ (W:OriginalPlaneAtlas.Index m k→ι→Submodule ℝ Z) (L':OriginalPlaneAtlas.Index m k→Set (ι×ℕ)) (R:Set (Z→L[ℝ]Z)),
      let Bad:=⋃ (j:OriginalPlaneAtlas.Index m k) (l:L' j),OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2
      (∀ j (l:L' j),dimH (OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2)≤
        ((k*(m-k)-(k-l.val.2)*(Module.finrank ℝ (W j l.val.1)-l.val.2):ℕ):ℝ≥0∞)) ∧
      dimH Bad≤((k*(m-k)-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧ MeasurableSet R ∧ dimH R≤((k*(m-k)-q:ℕ):ℝ≥0∞) ∧
      ∀ K:Submodule ℝ Z,Module.finrank ℝ K=k → K.starProjection∉Bad∪R →OriginalPlaneRegular.onPlane ρ K:=by
  classical
  intro E' ξ ρ grid gridJ
  apply OriginalGlobalProjection.assemble basis h t
  intro j
  let H:=OriginalPlaneAtlas.H basis j
  let T':=OriginalPlaneAtlas.T basis j
  let C:=(OriginalPlaneAtlas.matrixEq k (m-k)).toContinuousLinearMap
  obtain ⟨L',R,valid,me,rd,good⟩:=OriginalAffineChartLaw.law hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr e hdim hq hqb H T' (OriginalPlaneAtlas.coords basis j) C (OriginalPlaneAtlas.matrixEq k (m-k)).surjective G₀ c₀ rank V whole all h hw pos t source dim joint hsc hscJ hi hj low minD minJ frostman grid gridJ
  refine ⟨fun i=>(G₀.comp (V i).subtypeL).range,L',R,source,valid,rd,?_⟩;intro a ha
  let Q:=OriginalPlaneAtlas.Q basis j a
  apply OriginalPlaneRegular.pass ρ Q (fun y=>⟨_,OriginalPlaneAtlas.inverse basis j a y⟩)
  change PhysicalBandDensity.Regular ((ξ.map (fun x=>c₀+G₀ x)).map Q)
  rw [Measure.map_map Q.continuous.measurable (measurable_const.add G₀.continuous.measurable)]
  exact good a ha
#print axioms law
end ConditionalPowers.OriginalAffineGrassmann
