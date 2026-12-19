import ConditionalPowers.OriginalPhysicalStarLaw
import ConditionalPowers.OriginalOrderedEdges
import ConditionalPowers.OriginalGraphSetLaw
import ConditionalPowers.OriginalGraphBoxSource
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
/-- Exhibit original analytic and independent similarity source data for this star. May use a different finite factorization at each occurrence; no star output density or conditional-dimension claim is a field. The original Section 2 and scalar-null inputs appear explicitly. -/
inductive Source : {s:ℕ}→(Fin s→Edge Y)→(Fin s→Measure Y)→Measure Y→ℝ→Prop where
  | ofData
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
    (nullPin:∀ i x δ,0<δ → OriginalPinProductNull.familyNull (mPin i) (ball x δ))
    (c:Fin (n+1)→ℝ≥0) (center:ℝ≥0)
    (grouped:((addressLaw p).map (RealStopGeometry.eval code)).map group=Measure.pi mPin)
    (nullC:OriginalPinProductNull.familyNull (((addressLaw p').map (RealStopGeometry.eval ec)).map e) O)
    (grid:DimensionSourceCap.UniformGridInput ((addressLaw p').map (RealStopGeometry.eval ec)) dim) (gridJ:DimensionSourceCap.UniformGridInput ((addressLaw p').map (RealStopGeometry.eval ec)) joint)
    (sd:exactLocal ((addressLaw p').map (RealStopGeometry.eval ec)) r) (ed:exactLocal (((((addressLaw p').map (RealStopGeometry.eval ec))).restrict (e ⁻¹' O)).map (G ∘ e)) t):
    Source edge (fun i:Fin (n+1)=>(c i • (mPin i).restrict ((S i) ⁻¹' O)).map (G ∘ (S i))) (center • (((((addressLaw p').map (RealStopGeometry.eval ec))).restrict (e ⁻¹' O)).map (G ∘ e))) t
set_option maxHeartbeats 1800000 in
theorem star {s:ℕ} {E:Fin s→Edge Y} {m:Fin s→Measure Y} {μ:Measure Y} [IsFiniteMeasure μ] {t:ℝ} (source:Source E m μ t):
    ∀ᵐ u ∂Measure.pi m,μ.map (actual E u)≪volume ∧ ∀ᵐ v ∂μ.map (actual E u),exactLocal (condDistrib id (actual E u) μ v) (t-s):=by
  cases source with
  | @ofData I _ _ A T _ _ _ _ _ _ _ _ _ F _ _ _ _ _ J _ _ Ac Tc _ _ _ _ _ _ _ _ _ _ _ _ n _ _ _ _ _ _ p _ pos L b code mc rec d m D hm hd hD hmax pad hL R hR rad full p' _ Lc bc ec mec cec er dc pc lc Dc m' Rc hDc maxc hm' hd' hRc cr e group O oO con ne G mg an S sa edge rank dim joint hsc hscJ hi hj ι _ U whole ut h hw hp t r big src lo att attJ mPin _ nullPin c center grouped nullC grid gridJ sd ed =>
    exact OriginalPhysicalStarLaw.graph_input p pos L b code mc rec d hm hd hD hmax pad hL hR rad full p' Lc bc ec mec cec er dc pc lc hDc maxc hm' hd' hRc cr e group O oO con ne G mg an S sa edge rank dim joint hsc hscJ hi hj U whole ut h hw hp t r big src lo att attJ mPin nullPin c center grouped nullC grid gridJ sd ed
/-- Genuine mixed graph, arbitrary admissible finite vertex order with a possibly empty initial list of pins. The source interface contains original data only, not star laws. -/
theorem measure {a n k K:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin k→ℝ} (order:OriginalOrderedEdges.Order a K f)
    (m:Fin a→Measure Y) [∀ i,IsProbabilityMeasure (m i)] (μ:Measure Y) [IsProbabilityMeasure μ] (t:ℝ)
    (ed:exactLocal μ t) (big:(K:ℝ)<t)
    (src:∀ {b s:ℕ},s≠0 → s≤K → ∀ (j:Fin s↪Fin a⊕Fin b) (E:Fin s→Edge Y),Source E (fun i=>mixed m μ (j i)) μ t):
    ∀ᵐ p ∂Measure.pi m,good μ t (f p):=by
  have h:=OriginalOrderedEdges.build order m μ t (fun hs hk j E=>star (src hs hk j E))
  exact OriginalPinnedGraph.law m μ ed big h.2
/-- From compact class approximants and the actual mixed source data: a full-dimensional nonempty set of distinct pins, with positive image volume and the exact ESSENTIAL fibre supremum for each one. -/
theorem sets {a n k K:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin k→ℝ} (order:OriginalOrderedEdges.Order a K f)
    (S:Set Y) (t:ℝ) (μ:ℕ→Measure Y) [∀ i,IsProbabilityMeasure (μ i)] (C:ℕ→Set Y) (comp:∀ i,IsCompact (C i))
    (sub:∀ i,C i⊆S) (car:∀ i,∀ᵐ x ∂μ i,x∈C i) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t))
    (ed:∀ i,exactLocal (μ i) (d i)) (large:∀ i,(K:ℝ)<d i)
    (nonneg:0≤t) (parts:ℕ→Set Y) (inc:S⊆⋃ j,parts j) (covers:∀ j,BoxProducts.coversAtMost (parts j) ⟨t,nonneg⟩)
    (src:∀ i l:ℕ,∀ {b s:ℕ},s≠0 → s≤K → ∀ (j:Fin s↪Fin a⊕Fin b) (E:Fin s→Edge Y),Source E (fun v=>mixed (fun _:Fin a=>μ i) (μ l) (j v)) (μ l) (d l)):
    let P:={p∈OriginalGraphSetPass.tuples a S|Injective p ∧ OriginalGraphSetPass.SetLaw S t (f p)}
    dimH P=ENNReal.ofReal (a*t) ∧ P.Nonempty:=by
  have h (i l:ℕ):=(OriginalOrderedEdges.build order (fun _:Fin a=>μ i) (μ l) (d l) (fun hs hk j E=>star (src i l hs hk j E)))
  exact OriginalGraphSetLaw.pass S t f (fun p=>((h 0 0).1 p).continuous) (fun p=>((h 0 0).1 p).locallyLipschitzOn) μ C comp sub car d lim ed large (by simpa [OriginalGraphSetPass.tuples,BoxProducts.powerSet,Set.pi] using OriginalGraphBoxSource.powers S parts inc nonneg covers a) (by simpa [OriginalGraphSetPass.tuples,BoxProducts.powerSet,Set.pi] using OriginalGraphBoxSource.powers S parts inc nonneg covers n) (fun i l=>(h i l).2)
#print axioms star
#print axioms measure
#print axioms sets
end ConditionalPowers.OriginalGeometricGraph
