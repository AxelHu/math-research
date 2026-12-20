import ConditionalPowers.OriginalGrassmannSourceLaw
import ConditionalPowers.OriginalSourceNull
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalGrassmannMeasure
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedActiveCells StoppedCellWeights
  StoppedFloorCells StoppedDoubleDeletion BandDeletion LocalizedTail UnitAddTorus TorusChart TorusCell
  PowerExpansion DyadicEnergy GeometricMixtureDecay FixedKernelFrame TransverseParameterChart
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,FiniteDimensional ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

local instance kernelCompleteProduct {k:ℕ} (P:F→L[ℝ]Target k) : CompleteSpace P.ker := by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

open Real PhysicalJointRows
open RawBoundedMatrixChart

open Function WindowCell WindowLayer WindowIteration BandDeletion
variable {Z Y:Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace (Z→L[ℝ]Z)] [BorelSpace (Z→L[ℝ]Z)]

open PhysicalSimilarityCriterion RealStopGeometry FirstGoodCylinders QuantifiedCylinders PhysicalBandDensity FibreMeasure

/-! Both formerly external analytic nullity and Euclidean Borel Frostman now follow from source data. Positivity and full span refer to the actual coded probability, and the analytic domain is connected. -/
theorem measure_fromProduct {ι:Type*} [Countable ι] {m k q : ℕ} [∀ i,TopologicalSpace (Letters i)] [∀ i,DiscreteTopology (Letters i)] [∀ i,BorelSpace (Letters i)] [∀ i,Nonempty (Letters i)] [StandardBorelSpace (∀ i,T i)] [HasBesicovitchCovering (∀ i,T i)] [HasBesicovitchCovering Z] [StandardBorelSpace Z]
    (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (e : (∀ i,T i)≃L[ℝ] F)

    [MeasurableSpace (F→L[ℝ]Target k)] [BorelSpace (F→L[ℝ]Target k)]
    (hdim:k<Module.finrank ℝ F) (hq:1≤q) (hqb:q≤k*(m-k)) (basis:Module.Basis (Fin m) ℝ Z)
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
    (s:ℝ) (positive:∀ i a,0<p i {a})
    (full:∀ P:(∀ i,T i)→L[ℝ]ℝ,‖P‖=1→∃ x y,P (RealStopGeometry.eval code x)≠P (RealStopGeometry.eval code y))
    (conn:IsPreconnected U):
    let E':=RealStopGeometry.eval code
    let ξ:=(addressLaw p).map E'
    let μ:=addressLaw p
    let ρ:=(ξ.restrict U).map G
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    exactLocal ξ s → exactLocal ρ t →
    ∃ (W:OriginalPlaneAtlas.Index m k→ι→Submodule ℝ Z) (L':OriginalPlaneAtlas.Index m k→Set (ι×ℕ)) (R:Set (Z→L[ℝ]Z)),
      let Bad:=⋃ (j:OriginalPlaneAtlas.Index m k) (l:L' j),OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2
      (∀ j (l:L' j),dimH (OriginalGlobalSchubert.variety k (W j l.val.1) l.val.2)≤
        ((k*(m-k)-(k-l.val.2)*(Module.finrank ℝ (W j l.val.1)-l.val.2):ℕ):ℝ≥0∞)) ∧
      dimH Bad≤((k*(m-k)-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧ MeasurableSet R ∧ dimH R≤((k*(m-k)-q:ℕ):ℝ≥0∞) ∧
      ∀ K:Submodule ℝ Z,Module.finrank ℝ K=k → K.starProjection∉Bad∪R →
        OriginalProjectedPieces.PlaneLaw (fun Vs:Set (Rect Letters)=>{w:Sync Letters // First Vs w})
          (ξ.restrict U) G (G∘E') (fun _ w=>μ.restrict (fibre w.val)) (t-k) (s-k) K:=by
  intro E' ξ μ ρ gd gj
  exact OriginalGrassmannMeasure.measure_fromSource hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr e hdim hq hqb basis G mG U oU analytic coded upper max' V whole all h hw pos t source dim joint hsc hscJ hi hj low minD minJ s gd gj
    (fun f hf witness=>OriginalSourceNull.ae p L b' code hE rec d hmin hd hB hmax pad hL hr positive full oU conn hf witness)
#print axioms measure_fromProduct
end ConditionalPowers.OriginalGrassmannMeasure
