import ConditionalPowers.OriginalGeometricGraph
import ConditionalPowers.OriginalSourceNull
import ConditionalPowers.OriginalNullReadout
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
omit [FiniteDimensional ℝ Y] [BorelSpace Y] [HasBesicovitchCovering Y] in
/-- Both analytic-null fields of the graph source are now conclusions about the actual measures, including separately scaled finite marginals of the true grouped pin probability. -/
theorem Source.product
    {I:Type} [Fintype I] [DecidableEq I] {A T:I→Type}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
    {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {J:Type} [Fintype J] [DecidableEq J] {Ac Tc:J→Type}
    [∀ j,Fintype (Ac j)] [∀ j,MeasurableSpace (Ac j)] [∀ j,MeasurableSingletonClass (Ac j)]
    [∀ j,NormedAddCommGroup (Tc j)] [∀ j,NormedSpace ℝ (Tc j)] [∀ j,FiniteDimensional ℝ (Tc j)]
    [∀ j,MeasurableSpace (Tc j)] [∀ j,BorelSpace (Tc j)] [∀ j,SecondCountableTopology (Tc j)]


    [StandardBorelSpace (∀ i,T i)] [StandardBorelSpace (∀ j,Tc j)] [HasBesicovitchCovering (∀ j,Tc j)]
    {n:ℕ} [MeasurableSpace (F→L[ℝ]V (n+1))] [BorelSpace (F→L[ℝ]V (n+1))] [∀ j,TopologicalSpace (Ac j)] [∀ j,DiscreteTopology (Ac j)] [∀ j,BorelSpace (Ac j)] [∀ j,Nonempty (Ac j)]
    (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (pos:∀ i a,0<p i {a})
    (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i) (mc:∀ i,Measurable (code i))
    (rec:∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d:∀ i,A i→ℝ) {m D:ℝ} (hm:0<m) (hd:∀ i a,m≤d i a) (hD:0≤D) (hmax:∀ i a,d i a≤D) (pad:∀ i,A i)
    (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) {R:ℝ} (hR:0≤R) (rad:∀ x,‖RealStopGeometry.eval code x‖≤R)
    (full:∀ u:(∀ i,T i)→L[ℝ]ℝ,‖u‖=1 → ∃ x y,u (RealStopGeometry.eval code x)≠u (RealStopGeometry.eval code y))
    (p':∀ j,Measure (Ac j)) [∀ j,IsProbabilityMeasure (p' j)]
    (Lc:∀ j,Ac j→Tc j→L[ℝ]Tc j) (bc:∀ j,Ac j→Tc j) (ec:∀ j,(ℕ→Ac j)→Tc j)
    (mec:∀ j,Measurable (ec j)) (cec:Continuous (RealStopGeometry.eval ec))
    (er:∀ j x,ec j x=bc j (x 0)+Lc j (x 0) (ec j (fun l=>x (l+1))))
    (dc:∀ j,Ac j→ℝ) (pc:∀ j,Ac j) (lc:∀ j a x,‖Lc j a x‖=exp (-dc j a)*‖x‖)
    {Dc m' Rc:ℝ} (hDc:0≤Dc) (maxc:∀ j a,dc j a≤Dc) (hm':0<m') (hd':∀ j a,m'≤dc j a) (hRc:0≤Rc) (cr:∀ x,‖RealStopGeometry.eval ec x‖≤Rc)
    (positive:∀ j a,0<p' j {a})
    (fullC:∀ P:(∀ j,Tc j)→L[ℝ]ℝ,‖P‖=1→∃ x y,P (RealStopGeometry.eval ec x)≠P (RealStopGeometry.eval ec y))
    (e:(∀ j,Tc j)≃L[ℝ]F) (group:(∀ i,T i)≃L[ℝ](Fin (n+1)→F))
    (O:Set F) (oO:IsOpen O) (con:IsPreconnected O) (ne:O.Nonempty)
    (G:F→Y) (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    (S:Fin (n+1)→F≃ₜF) (sa:∀ i z,AnalyticAt ℝ (S i) z) (edge:Fin (n+1)→OriginalMixedStarEdges.Edge Y)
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
    (mPin:Fin (n+1)→Measure F) [∀ i,IsFiniteMeasure (mPin i)]
    (c:Fin (n+1)→ℝ≥0) (center:ℝ≥0)
    (grouped:((addressLaw p).map (RealStopGeometry.eval code)).map group=Measure.pi mPin)
    (grid:DimensionSourceCap.UniformGridInput ((addressLaw p').map (RealStopGeometry.eval ec)) dim) (gridJ:DimensionSourceCap.UniformGridInput ((addressLaw p').map (RealStopGeometry.eval ec)) joint)
    (sd:exactLocal ((addressLaw p').map (RealStopGeometry.eval ec)) r) (ed:exactLocal (((((addressLaw p').map (RealStopGeometry.eval ec))).restrict (e ⁻¹' O)).map (G ∘ e)) t):
    Source edge (fun i:Fin (n+1)=>(c i • (mPin i).restrict ((S i) ⁻¹' O)).map (G ∘ (S i))) (center • (((((addressLaw p').map (RealStopGeometry.eval ec))).restrict (e ⁻¹' O)).map (G ∘ e))) t:=by
  let ν:=(addressLaw p).map (RealStopGeometry.eval code)
  have hcode : Measurable (RealStopGeometry.eval code):=measurable_pi_lambda _ fun i=>(mc i).comp (measurable_pi_apply i)
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map hcode.aemeasurable
  have pin:OriginalNullReadout.All ν:=fun _ ou conn f af w=>OriginalSourceNull.ae p L b code mc rec d hm hd hD hmax pad hL rad pos full ou conn af w
  have cent:OriginalNullReadout.All ((addressLaw p').map (RealStopGeometry.eval ec)):=fun _ ou conn f af w=>OriginalSourceNull.ae p' Lc bc ec mec er dc hm' hd' hDc maxc pc lc cr positive fullC ou conn af w
  exact Source.ofData p pos L b code mc rec d hm hd hD hmax pad hL hR rad full p' Lc bc ec mec cec er dc pc lc hDc maxc hm' hd' hRc cr e group O oO con ne G mg an S sa edge rank dim joint hsc hscJ hi hj U whole ut h hw hp t r big src lo att attJ mPin
    (fun i x δ _=>OriginalNullReadout.grouped mPin ν group grouped pin i x δ) c center grouped
    (OriginalNullReadout.equiv cent e O oO con) grid gridJ sd ed
#print axioms Source.product
end ConditionalPowers.OriginalGeometricGraph
