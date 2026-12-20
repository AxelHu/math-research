import ConditionalPowers.OriginalGraphProductSource
import ConditionalPowers.OriginalGroupedSources
import ConditionalPowers.OriginalAddressSpan
import Mathlib.Tactic
noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Function Real Metric Topology
open scoped ENNReal NNReal FourierTransform
namespace ConditionalPowers.OriginalGeometricGraph
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail RealStopGeometry
open PhysicalSimilarityCriterion FirstGoodCylinders PhysicalJointRows PhysicalBandDensity FibreMeasure QuantifiedCylinders
open OriginalMixedStarMaps OriginalMixedStarArms OriginalMixedStarJet OriginalMixedStarRows OriginalChartStrictness
open OriginalMixedStarEdges OriginalGraphFiniteStep OriginalPinnedGraph
variable {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [HasBesicovitchCovering Y]
set_option maxHeartbeats 1800000 in
omit [FiniteDimensional ℝ Y] [BorelSpace Y] [HasBesicovitchCovering Y] in
/-- For all vertex roles in the original probability theorem, use the same actual restricted observation law. The finite groups, their true marginal equation, and each separate normalization are built here. -/
theorem Source.same
    {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {J:Type} [Fintype J] [DecidableEq J] {Ac Tc:J→Type}
    [∀ j,Fintype (Ac j)] [∀ j,MeasurableSpace (Ac j)] [∀ j,MeasurableSingletonClass (Ac j)]
    [∀ j,NormedAddCommGroup (Tc j)] [∀ j,NormedSpace ℝ (Tc j)] [∀ j,FiniteDimensional ℝ (Tc j)]
    [∀ j,MeasurableSpace (Tc j)] [∀ j,BorelSpace (Tc j)] [∀ j,SecondCountableTopology (Tc j)]


    [StandardBorelSpace (∀ j,Tc j)] [HasBesicovitchCovering (∀ j,Tc j)]
    {n:ℕ} [MeasurableSpace (F→L[ℝ]V (n+1))] [BorelSpace (F→L[ℝ]V (n+1))] [∀ j,TopologicalSpace (Ac j)] [∀ j,DiscreteTopology (Ac j)] [∀ j,BorelSpace (Ac j)] [∀ j,Nonempty (Ac j)]
    (p':∀ j,Measure (Ac j)) [∀ j,IsProbabilityMeasure (p' j)]
    (Lc:∀ j,Ac j→Tc j→L[ℝ]Tc j) (bc:∀ j,Ac j→Tc j) (ec:∀ j,(ℕ→Ac j)→Tc j)
    (mec:∀ j,Measurable (ec j)) (cec:Continuous (RealStopGeometry.eval ec))
    (er:∀ j x,ec j x=bc j (x 0)+Lc j (x 0) (ec j (fun l=>x (l+1))))
    (dc:∀ j,Ac j→ℝ) (pc:∀ j,Ac j) (lc:∀ j a x,‖Lc j a x‖=exp (-dc j a)*‖x‖)
    {Dc m' Rc:ℝ} (hDc:0≤Dc) (maxc:∀ j a,dc j a≤Dc) (hm':0<m') (hd':∀ j a,m'≤dc j a) (hRc:0≤Rc) (cr:∀ x,‖RealStopGeometry.eval ec x‖≤Rc)
    (positive:∀ j a,0<p' j {a})
    (spans:∀ j,affineSpan ℝ (Set.range (ec j))=⊤)
    (e:(∀ j,Tc j)≃L[ℝ]F)
    (O:Set F) (oO:IsOpen O) (con:IsPreconnected O) (ne:O.Nonempty)
    (G:F→Y) (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    (edge:Fin (n+1)→OriginalMixedStarEdges.Edge Y)
    (rank:n+1<Module.finrank ℝ F)
    (dim:((∀ j,Tc j)→L[ℝ](Fin (n+1)→ℝ))→ℝ) (joint:((∀ j,Tc j)→L[ℝ](Option (Fin (n+1))→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun M:F→L[ℝ]V (n+1)=>dim ((EuclideanTailCap.supMap (n+1)).comp (M.comp e.toContinuousLinearMap)))
    (hscJ:LowerSemicontinuous fun q:(F→L[ℝ]V (n+1))×Metric.sphere (0:F) 1=>joint ((join ((EuclideanTailCap.supMap (n+1)).comp q.1) (innerSL ℝ q.2.val)).comp e.toContinuousLinearMap))
    (hi:∀ M B,B∈closure (frames Lc dc pc) → dim (M.comp B)=dim M)
    (hj:∀ M B,B∈closure (frames Lc dc pc) → joint (M.comp B)=joint M)
    {ι:Type} [Countable ι] (U:ι→Submodule ℝ F) (whole:ι) (ut:U whole=⊤) (h:ι→ℝ) (hw:h whole=0) (hp:∀ i,i≠whole → 0<h i)
    (t r:ℝ) (big:((n+1:ℕ):ℝ)<t) (src:∀ i,∃ x∈O,t≤rk (fderiv ℝ G x) (U i)+h i)
    (lo:∀ M i,dim (M.comp e.toContinuousLinearMap)≤rk M (U i)+h i)
    (att:∀ M,∃ i,dim (M.comp e.toContinuousLinearMap)=rk M (U i)+h i)
    (attJ:∀ M,∃ i,joint (M.comp e.toContinuousLinearMap)=rk M (U i)+h i)
    (c:ℝ≥0)
    (grid:DimensionSourceCap.UniformGridInput ((addressLaw p').map (RealStopGeometry.eval ec)) dim) (gridJ:DimensionSourceCap.UniformGridInput ((addressLaw p').map (RealStopGeometry.eval ec)) joint)
    (sd:exactLocal ((addressLaw p').map (RealStopGeometry.eval ec)) r) (ed:exactLocal (((((addressLaw p').map (RealStopGeometry.eval ec))).restrict (e ⁻¹' O)).map (G ∘ e)) t):
    let ξ:=(addressLaw p').map (RealStopGeometry.eval ec)
    let μ:=c • ((ξ.restrict (e ⁻¹' O)).map (G ∘ e))
    Source edge (fun _=>μ) μ t:=by
  classical
  intro ξ μ
  let J':=Sigma (fun _:Fin (n+1)=>J)
  let cov:=fun q:J'=>ec q.2
  have cp:Measurable (RealStopGeometry.eval ec):=cec.measurable
  letI:IsProbabilityMeasure ξ:=Measure.isProbabilityMeasure_map cp.aemeasurable
  letI:IsProbabilityMeasure (ξ.map e):=Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  letI (j:J):CompleteSpace (Tc j):=FiniteDimensional.complete ℝ _
  let rmap:=OriginalGroupedSources.group (fun _:Fin (n+1)=>e)
  have rad (x:Addr (fun q:J'=>Ac q.2)):‖RealStopGeometry.eval cov x‖≤Rc:=by
    apply (pi_norm_le_iff_of_nonneg hRc).mpr
    intro q
    exact (norm_le_pi_norm (RealStopGeometry.eval ec (fun j=>x ⟨q.1,j⟩)) q.2).trans (cr _)
  have pinFull:=OriginalAddressSpan.rows cov (fun q (_:ℕ)=>pc q.2) (fun q=>spans q.2)
  have centFull:=OriginalAddressSpan.rows ec (fun j (_:ℕ)=>pc j) spans
  have grouped:=OriginalGroupedSources.law (I:=Fin (n+1)) (J:=fun _=>J) (fun _=>p') (fun _=>ec) (fun _=>mec) (fun _=>e)
  have src':=Source.product (I:=J') (A:=fun q=>Ac q.2) (T:=fun q=>Tc q.2) (fun q=>p' q.2) (fun q=>positive q.2) (fun q=>Lc q.2) (fun q=>bc q.2)
    cov (fun q=>mec q.2) (fun q=>er q.2) (fun q=>dc q.2) hm' (fun q=>hd' q.2) hDc (fun q=>maxc q.2) (fun q=>pc q.2) (fun q=>lc q.2) hRc rad pinFull
    p' Lc bc ec mec cec er dc pc lc hDc maxc hm' hd' hRc cr positive centFull e rmap O oO con ne G mg an
    (fun _=>Homeomorph.refl F) (fun _ _=>analyticAt_id) edge rank dim joint hsc hscJ hi hj U whole ut h hw hp t r big src lo att attJ
    (fun _=>ξ.map e) (fun _=>c) c grouped grid gridJ sd ed
  have same:(c • ((ξ.map e).restrict O)).map G=μ:=by
    rw [Measure.map_smul,Measure.restrict_map e.continuous.measurable oO.measurableSet,Measure.map_map mg e.continuous.measurable]
  exact (show (fun _:Fin (n+1)=>(c • ((ξ.map e).restrict O)).map G)=fun _=>μ from funext fun _=>same) ▸ src'
#print axioms Source.same
end ConditionalPowers.OriginalGeometricGraph
