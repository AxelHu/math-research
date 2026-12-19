import ConditionalPowers.OriginalChartExceptionalTest
import ConditionalPowers.OriginalTransferStatement
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalChartProjectionLaw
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

open PhysicalSimilarityCriterion RealStopGeometry FirstGoodCylinders QuantifiedCylinders PhysicalBandDensity FibreMeasure

/-- In ordinary Grassmann matrix coordinates, the actual projected law is a
countable sum of regular unrestricted cylinder contributions and both
conditional measures have the stated exact dimensions, except on the
rounded Schubert obstruction and the smaller Frostman remainder. -/
theorem measure {ι:Type*} [Countable ι] {b k q : ℕ} [∀ i,TopologicalSpace (Letters i)] [∀ i,DiscreteTopology (Letters i)] [∀ i,BorelSpace (Letters i)] [∀ i,Nonempty (Letters i)] [StandardBorelSpace (∀ i,T i)] [HasBesicovitchCovering (∀ i,T i)] [HasBesicovitchCovering Z] [StandardBorelSpace Z]
    (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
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
    (s:ℝ) (frostman:∀ K:Set (TubeGridLabels.E b),MeasurableSet K → ((b-q:ℕ):ℝ≥0∞)<dimH K → ∃ (ν:Measure (TubeGridLabels.E b)),IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν,a∈K) ∧ ∃ c γ:ℝ,0<γ ∧ ∀ a r,0<r → r≤1 → ν.real (ball a r)≤c*r^(((b-q:ℕ):ℝ)+γ)):
    let E':=RealStopGeometry.eval code
    let ξ:=(addressLaw p).map E'
    let Q:=fun a:TubeGridLabels.E b=>H+(C a).comp T'
    let μ:=addressLaw p
    let ρ:=(ξ.restrict U).map G
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    (∀ f:(∀ i,T i)→ℝ,AnalyticOnNhd ℝ f U → (∃ z∈U,f z≠0) → ∀ᵐ x ∂ξ.restrict U,f x≠0) →
    exactLocal ξ s → exactLocal ρ t →
    ∃ (W:ι→Submodule ℝ Z) (L':Set (ι×ℕ)) (R:Set (TubeGridLabels.E b)),
      let Bad:=⋃ l:L',{a:TubeGridLabels.E b|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}
      (∀ i,t≤Module.finrank ℝ (W i)+h i) ∧
      (∀ l∈L',l.2<k ∧ l.2≤Module.finrank ℝ (W l.1) ∧ (l.2:ℝ)+h l.1≤k) ∧
      (∀ l:L',dimH {a:TubeGridLabels.E b|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}≤
        ((b-(k-l.val.2)*(Module.finrank ℝ (W l.val.1)-l.val.2):ℕ):ℝ≥0∞)) ∧
      MeasurableSet Bad ∧ MeasurableSet R ∧ dimH Bad≤((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧ dimH R≤((b-q:ℕ):ℝ≥0∞) ∧
      ∀ a∉Bad∪R,
        (∃ Vs:Set (Rect Letters),ρ.map (Q a)=Measure.sum (fun w:{w:Sync Letters // First Vs w}=>((μ.restrict (fibre w.val)).map ((Q a) ∘G∘E'))) ∧
            ∀ w:{w:Sync Letters // First Vs w},Regular ((μ.restrict (fibre w.val)).map ((Q a) ∘G∘E'))) ∧
        ∀ᵐ y ∂ρ.map (Q a),exactLocal (condDistrib id (Q a) ρ y) (t-k) ∧ exactLocal (condDistrib id ((Q a)∘G) (ξ.restrict U) y) (s-k):=by
  classical
  intro E' ξ Q μ ρ grid gridJ zero sourceED imageED
  let φ:=Classical.choose (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
  obtain ⟨W,L',R,cost,valid,each,me,re,bound,rb,good⟩:=OriginalChartExceptionalTest.tests hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr e hdim hq hqb H T' coord C hC G mG U oU analytic coded upper max' V whole all h hw pos t source dim joint hsc hscJ hi hj low minD minJ frostman grid gridJ zero
  refine ⟨W,L',R,cost,valid,each,me,re,bound,rb,?_⟩;intro a ha
  have radius (i:I) (x:ℕ→Letters i):‖code i x‖≤R₀:=by
    let z:Addr Letters:=Function.update (fun j _=>pad j) i x
    have hz:z i=x:=Function.update_self _ _ _
    have at':=norm_le_pi_norm (fun j=>code j (z j)) i
    rw [hz] at at';exact at'.trans (hr z)
  have diam (i:I) (x y:ℕ→Letters i):dist (code i x) (code i y)≤2*R₀:=by
    rw [dist_eq_norm];exact (norm_sub_le _ _).trans ((add_le_add (radius i x) (radius i y)).trans_eq (two_mul _).symm)
  have hG:LocallyLipschitzOn U G:=by
    intro x hx;obtain ⟨K,W,hW,lip⟩:=((analytic x hx).contDiffAt (n:=1)).exists_lipschitzOnWith
    exact ⟨K,W,mem_nhdsWithin_of_mem_nhds hW,lip⟩
  have fx:LocallyLipschitzOn univ (Q a):=(Q a).lipschitz.locallyLipschitz.locallyLipschitzOn
  have horig:=Classical.choose_spec (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
  have one:(∫ x,φ x)=1:=horig.choose_spec.1
  apply OriginalTransferStatement.lemma_five_one p d pad (B+1) bmin (2*R₀) (by linarith) hmin (by positivity)
    (fun i l=>(hmax i l).trans (by linarith)) hd code diam (fun i l y=>b' i l+L i l y)
    (fun i l=>measurable_const.add (L i l).continuous.measurable) _ rec G mG U oU hG (Q a) (Q a).continuous.measurable univ isOpen_univ fx φ one t s (ae_of_all _ (fun _=>mem_univ _)) sourceED imageED (good a ha)
  intro i l x y;rw [dist_add_left,dist_eq_norm,←map_sub,hL,dist_eq_norm]
#print axioms measure
end ConditionalPowers.OriginalChartProjectionLaw
