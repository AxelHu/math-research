import ConditionalPowers.OriginalChartProjectionLaw
import ConditionalPowers.OriginalGlobalProjection
import ConditionalPowers.OriginalProjectedPieces
import ConditionalPowers.OriginalChartExceptionalTest
import ConditionalPowers.OriginalTransferStatement
import ConditionalPowers.OriginalGrassmannMeasure
import ConditionalPowers.OriginalCountablePlanes
import ConditionalPowers.OriginalPlaneSetPassage
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalProjectedApproximant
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
    [mEnd:MeasurableSpace (Z→L[ℝ]Z)] [bEnd:BorelSpace (Z→L[ℝ]Z)]

open PhysicalSimilarityCriterion RealStopGeometry FirstGoodCylinders QuantifiedCylinders PhysicalBandDensity FibreMeasure

/-- The previously proved whole Grassmann measure theorem supplies precisely the individual input to the set-approximation theorem, retaining the actual incidence varieties and both dimension bounds. -/
theorem source {ι:Type*} [Countable ι] {m k q : ℕ} [∀ i,TopologicalSpace (Letters i)] [∀ i,DiscreteTopology (Letters i)] [∀ i,BorelSpace (Letters i)] [∀ i,Nonempty (Letters i)] [StandardBorelSpace (∀ i,T i)] [HasBesicovitchCovering (∀ i,T i)] [HasBesicovitchCovering Z] [StandardBorelSpace Z]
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
    (s:ℝ) (frostman:∀ K:Set (TubeGridLabels.E (k*(m-k))),MeasurableSet K → ((k*(m-k)-q:ℕ):ℝ≥0∞)<dimH K → ∃ (ν:Measure (TubeGridLabels.E (k*(m-k)))),IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν,a∈K) ∧ ∃ c γ:ℝ,0<γ ∧ ∀ a r,0<r → r≤1 → ν.real (ball a r)≤c*r^(((k*(m-k)-q:ℕ):ℝ)+γ)):
    let E':=RealStopGeometry.eval code
    let ξ:=(addressLaw p).map E'
    let ρ:=(ξ.restrict U).map G
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    (∀ f:(∀ i,T i)→ℝ,AnalyticOnNhd ℝ f U → (∃ z∈U,f z≠0) → ∀ᵐ x ∂ξ.restrict U,f x≠0) →
    exactLocal ξ s → exactLocal ρ t →
    OriginalCountablePlanes.Except k ((k*(m-k)-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ((k*(m-k)-q:ℕ):ℝ≥0∞)
      (fun K=>OriginalPlaneSetPassage.Good ρ (t-k) K):=by
  intro E' ξ ρ grid gridJ zero sourceED imageED
  obtain ⟨W,L',R,_,bd,mr,rd,valid⟩:=OriginalGrassmannMeasure.measure hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr e hdim hq hqb basis G mG U oU analytic coded upper max' V whole all h hw pos t source dim joint hsc hscJ hi hj low minD minJ s frostman grid gridJ zero sourceED imageED
  have mr':@MeasurableSet (Z→L[ℝ]Z) (borel _) R:=by rwa [←bEnd.measurable_eq]
  apply OriginalCountablePlanes.pack W L' R _ _ _ bd mr' rd
  intro K rk outside
  exact OriginalPlaneSetPassage.good_of_law _ _ _ _ _ _ _ K (valid K rk outside)
#print axioms source
end ConditionalPowers.OriginalProjectedApproximant
