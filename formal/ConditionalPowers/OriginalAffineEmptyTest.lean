import ConditionalPowers.OriginalStrictCoreTest
import ConditionalPowers.OriginalStoppedOrbitStrict
import ConditionalPowers.OriginalProjectionRectangle
import ConditionalPowers.OriginalSmoothPatch
import ConditionalPowers.OriginalFrostmanRestriction
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 450000
open MeasureTheory Set Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalAffineEmptyTest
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

/-- For an affine observation on the entire space, only the parameter
is localized: the exact derivative works on the empty prefix of the
actual address space, so this is one gain for the whole probability. -/
theorem empty {b k q : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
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

    (a:TubeGridLabels.E b) (G₀:(∀ i,T i)→L[ℝ]Z) (c₀:Z)
    (atPoint:Module.finrank ℝ G₀.range=q+k) (atParam:Surjective ((H+(C a).comp T').comp G₀))
    (α:ℝ) (hα:0<α)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun P:F→L[ℝ]Target k=>dim ((EuclideanTailCap.supMap k).comp (P.comp e.toContinuousLinearMap)))
    (hscJ:LowerSemicontinuous fun z:(F→L[ℝ]Target k)×Metric.sphere (0:F) 1=>
      joint ((join ((EuclideanTailCap.supMap k).comp z.1) (innerSL ℝ z.2.val)).comp e.toContinuousLinearMap))

    (hi:∀ P B,B∈closure (NormalizedWordOperator.frames L d pad) → dim (P.comp B)=dim P)
    (hj:∀ P B,B∈closure (NormalizedWordOperator.frames L d pad) → joint (P.comp B)=joint P)
    (ν:Measure (TubeGridLabels.E b)) [IsFiniteMeasure ν] (c γ:ℝ) (ag:α<γ/2)
    (frost:∀ p r,0<r → r≤1 → ν.real (ball p r)≤c*r^(((b-q:ℕ):ℝ)+γ)):
    let ξ:=(addressLaw p).map (RealStopGeometry.eval code)
    let P:=((H+(C a).comp T').comp G₀)
    let φ:=Classical.choose (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    dim ((EuclideanTailCap.supMap k).comp P)=k →
    (∀ (ℓ:F→L[ℝ]ℝ) (w:F),P (e.symm w)=0 → ℓ w≠0 →
      (k:ℝ)<joint ((join ((EuclideanTailCap.supMap k).comp (P.comp e.symm.toContinuousLinearMap)) ℓ).comp e.toContinuousLinearMap)) →
    ∃ A':Set (TubeGridLabels.E b),IsOpen A' ∧ a∈A' ∧
      ∀ δ:ℝ,0<δ → ∀ᵐ a' ∂ν.restrict A',
      Test p (fun i l y=>b' i l+L i l y) code (fun _=>[]) (fun y=>(H+(C a').comp T') (c₀+G₀ y)) d pad hmin hd φ δ:=by
  classical
  intro ξ P φ grid gridJ full gain
  let Q:=fun a':TubeGridLabels.E b=>H+(C a').comp T'
  let J:=fun _:(∀ i,T i)=>G₀
  let frames:=closure (NormalizedWordOperator.frames L d pad)
  let Γ:=(fun B:((∀ i,T i)→L[ℝ](∀ i,T i))=>B.comp e.symm.toContinuousLinearMap) '' frames
  have compactΓ:IsCompact Γ:=(NormalizedWordOperator.compact L d pad hL).image (continuous_id.clm_comp continuous_const)
  have ontoΓ:∀ B∈Γ,Surjective B:=by
    rintro _ ⟨C',hC',rfl⟩;exact (InvertibleFrames.bijective L d pad hL hB hmax C' hC').2.comp e.symm.surjective
  have cq:Continuous Q:=continuous_const.add (C.continuous.clm_comp continuous_const)
  let core:=(fun B:F→L[ℝ](∀ i,T i)=>(Q a).comp (G₀.comp B)) '' Γ
  obtain ⟨compactCore,ontoCore,D,compactD,ranks,shrink⟩:=OriginalProjectionRectangle.localize a (0:∀ i,T i) univ isOpen_univ (mem_univ _) Q cq J continuousOn_const (q+k) (fun _ _=>atPoint.le) atPoint atParam Γ compactΓ ontoΓ
  obtain ⟨full',gain'⟩:=OriginalStoppedOrbitStrict.orbit e P L d pad hL hB hmax dim joint hi hj full gain
  have base (B:F→L[ℝ]Target k) (hB:B∈core):B∈(fun c=>P.comp (c.comp e.symm.toContinuousLinearMap)) '' frames:=by
    obtain ⟨b,⟨c,hc,rfl⟩,rfl⟩:=hB;exact ⟨c,hc,rfl⟩
  obtain ⟨_,O,oO,inside,win⟩:=OriginalStrictCoreTest.test hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr e hdim hq hqb H T' coord C hC D compactD (fun z hz=>(ranks z hz).1) (fun z hz=>(ranks z hz).2) core compactCore ontoCore α hα dim joint hsc hscJ (fun B h=>full' B (base B h)) (fun B h=>gain' B (base B h)) hi hj grid gridJ
  obtain ⟨ε,hε,_,small⟩:=shrink O oO inside
  let A':=ball a ε
  refine ⟨A',isOpen_ball,mem_ball_self hε,?_⟩;intro δ hδ
  apply OriginalFrostmanRestriction.on_patch ν A' isOpen_ball.measurableSet c _ frost
  intro κ _ carried cap
  obtain ⟨c',cap'⟩:=cap
  have supp:∀ᵐ a' ∂κ,a'∈closedBall a ε:=(show ∀ᵐ a' ∂κ,a'∈A' from ae_iff.mpr carried).mono (fun _ h=>ball_subset_closedBall h)
  apply win (fun x=>c₀+G₀ x) J (measurable_const.add G₀.continuous.measurable) (fun _=>[]) A' 1 0 zero_lt_one le_rfl _ _ _ κ a ε hε.le supp c' γ ag cap' carried δ hδ
  · intro b _ z _ y _;exact (Q b).hasFDerivAt.comp y (G₀.hasFDerivAt.const_add c₀)
  · intro b _ z _ y _;simp [J]
  · intro b hb w hw B hB';exact small b (ball_subset_closedBall hb) 0 (mem_closedBall_self hε.le)
      (B.comp e.symm.toContinuousLinearMap) ⟨B,subset_closure hB',rfl⟩
#print axioms empty
end ConditionalPowers.OriginalAffineEmptyTest
