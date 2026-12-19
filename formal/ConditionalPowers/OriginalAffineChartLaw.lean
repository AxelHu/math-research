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
namespace ConditionalPowers.OriginalAffineChartLaw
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

/-- The original affine improvement in each ordinary matrix chart:
outside full fixed-subspace Schubert rank tests and the smaller
Frostman remainder, the entire probability has one regular density. -/
theorem law {ι:Type*} [Countable ι] {b k q : ℕ} [∀ i,TopologicalSpace (Letters i)] [∀ i,DiscreteTopology (Letters i)] [∀ i,BorelSpace (Letters i)] (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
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
    (frostman:∀ K:Set (TubeGridLabels.E b),MeasurableSet K → ((b-q:ℕ):ℝ≥0∞)<dimH K → ∃ (ν:Measure (TubeGridLabels.E b)),IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν,a∈K) ∧ ∃ c γ:ℝ,0<γ ∧ ∀ a r,0<r → r≤1 → ν.real (ball a r)≤c*r^(((b-q:ℕ):ℝ)+γ)):
    let E':=RealStopGeometry.eval code
    let ξ:=(addressLaw p).map E'
    let Q:=fun a:TubeGridLabels.E b=>H+(C a).comp T'
    let W:=fun i=>(G₀.comp (V i).subtypeL).range
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    ∃ (L':Set (ι×ℕ)) (R:Set (TubeGridLabels.E b)),
      let Bad:=⋃ l:L',{a:TubeGridLabels.E b|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}
      (∀ l∈L',l.2<k ∧ l.2≤Module.finrank ℝ (W l.1) ∧ (l.2:ℝ)+h l.1≤k) ∧
      MeasurableSet R ∧ dimH R≤((b-q:ℕ):ℝ≥0∞) ∧
      ∀ a∉Bad∪R,PhysicalBandDensity.Regular (ξ.map (fun x=>Q a (c₀+G₀ x))):=by
  classical
  intro E' ξ Q W grid gridJ
  let G:=fun x=>c₀+G₀ x
  have mG:Measurable G:=measurable_const.add G₀.continuous.measurable
  have cq:Continuous Q:=continuous_const.add (C.continuous.clm_comp continuous_const)
  obtain ⟨L',valid,exc,each,bound⟩:=OriginalSchubertExceptions.bound H T' coord C hC W h t source
  have ky:Module.finrank ℝ (Target k)=k:=by simp [Target]
  rw [ky] at valid exc
  let Bad:=⋃ l:L',{a:TubeGridLabels.E b|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}
  have mb:MeasurableSet Bad:=by
    apply MeasurableSet.iUnion;intro l
    let V':=W l.val.1
    let P':TubeGridLabels.E b→V'→L[ℝ]Target k:=fun a=>(H.comp V'.subtypeL)+(C a).comp (T'.comp V'.subtypeL)
    have ct:Continuous P':=continuous_const.add (C.continuous.clm_comp continuous_const)
    have op:=OriginalPairRanks.opened univ isOpen_univ P' ct.continuousOn (fun n=>l.val.2<n) (fun _ _ le h=>h.trans_le le)
    have eq:{a|OriginalSchubertExceptions.rankOn H T' C V' a≤l.val.2}={a|a∈univ ∧ l.val.2<Module.finrank ℝ (P' a).range}ᶜ:=by ext;simp [P',OriginalSchubertExceptions.rankOn]
    rw [eq];exact op.measurableSet.compl
  let φ:=Classical.choose (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
  let test:=fun a:TubeGridLabels.E b=>Test p (fun i l y=>b' i l+L i l y) code (fun _=>[]) (fun x=>Q a (G x)) d pad hmin hd φ 1
  let fail:={a|¬test a}
  have mt:MeasurableSet {a|test a}:=OriginalPhysicalBorelTest.test p _ (fun i l=>measurable_const.add (L i l).continuous.measurable) code hE _ _ (OriginalParameterMeasurability.joint Q cq G mG) d pad hmin hd φ 1
  have mf:MeasurableSet fail:=mt.compl
  refine ⟨L',fail\Bad,valid,mf.diff mb,?_,?_⟩
  · apply OriginalFailureSet.remainder fail Bad mf mb (b-q) frostman
    intro ν _ ae c γ hγ cap
    apply OriginalEmptyTransfer.glue
    filter_upwards [ae] with a clean
    let r:=fun i=>OriginalSchubertExceptions.rankOn H T' C (W i) a
    have ok (i:ι):¬(r i<k ∧ (r i:ℝ)+h i≤k):=fun p=>clean (exc ⟨i,p⟩)
    let P:=(Q a).comp G₀
    have same (i:ι):r i=OriginalChartStrictness.rk P (V i):=by
      let J:=G₀.comp (V i).subtypeL
      have eq:((H.comp (W i).subtypeL)+(C a).comp (T'.comp (W i).subtypeL)).range=(P.comp (V i).subtypeL).range:=by
        ext z;constructor
        · rintro ⟨⟨_,v,hv⟩,rfl⟩;exact ⟨v,congrArg (Q a) hv⟩
        · rintro ⟨v,rfl⟩;exact ⟨⟨J v,⟨v,rfl⟩⟩,rfl⟩
      exact congrArg (fun V':Submodule ℝ (Target k)=>Module.finrank ℝ V') eq
    have onto:Surjective P:=by
      apply LinearMap.range_eq_top.mp;apply Submodule.eq_top_of_finrank_eq
      have lo:k≤r whole:=le_of_not_gt (fun lt=>ok whole ⟨lt,by rw [hw,add_zero];exact_mod_cast lt.le⟩)
      have sub:(P.comp (V whole).subtypeL).range≤P.range:=by rintro _ ⟨v,rfl⟩;exact ⟨v.val,rfl⟩
      exact le_antisymm (Submodule.finrank_le _) (ky.trans_le ((same whole ▸ lo).trans (Submodule.finrank_mono sub)))
    have strict (i:ι) (hi:i≠whole):(k:ℝ)<OriginalChartStrictness.rk P (V i)+h i:=by
      rw [←same];by_contra! b
      have lt:(r i:ℝ)<k:=by linarith [pos i hi]
      exact ok i ⟨by exact_mod_cast lt,b⟩
    obtain ⟨full,gain⟩:=OriginalChartStrictness.strict e P onto V whole all h hw strict dim joint low minD minJ
    obtain ⟨A',o,ha,pass⟩:=OriginalAffineEmptyTest.empty hk p L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr e hdim hq hqb H T' coord C hC a G₀ c₀ rank onto (γ/4) (by positivity) dim joint hsc hscJ hi hj ν c γ (by linarith) cap grid gridJ full gain
    exact ⟨A',o,ha,(pass 1 zero_lt_one).mono (fun _ t h=>h t)⟩
  · intro a ha
    have pass:test a:=not_not.mp (fun f=>ha (or_iff_not_imp_left.mpr (fun ne=>⟨f,ne⟩)))
    obtain ⟨g,unit,_⟩:=Classical.choose_spec (OriginalLocalTest.local_test (A:=Letters) (T:=T) (b:=b) (EuclideanSpace.basisFun (Fin k) ℝ))
    exact OriginalEmptyTransfer.real p d pad (B+1) bmin (by linarith) hmin (fun i l=>(hmax i l).trans (by linarith)) hd code hE _ (fun i l=>measurable_const.add (L i l).continuous.measurable) rec _ ((Q a).continuous.measurable.comp mG) φ unit 1 pass
#print axioms law
end ConditionalPowers.OriginalAffineChartLaw
