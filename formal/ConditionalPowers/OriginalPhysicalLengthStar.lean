import ConditionalPowers.OriginalLengthStarLaw
import ConditionalPowers.OriginalLengthStarNormalize
import ConditionalPowers.OriginalPinGrouping
import ConditionalPowers.OriginalStarNormalize
import ConditionalPowers.OriginalMixedStarEdges
import Mathlib.Tactic
noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Function Real Metric Topology
open scoped ENNReal NNReal FourierTransform
namespace ConditionalPowers.OriginalPhysicalLengthStar
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail RealStopGeometry
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
open PhysicalSimilarityCriterion FirstGoodCylinders PhysicalJointRows PhysicalBandDensity FibreMeasure QuantifiedCylinders
variable {J:Type*} [Fintype J] [DecidableEq J] {Ac Tc:J→Type*}
    [∀ j,Fintype (Ac j)] [∀ j,MeasurableSpace (Ac j)] [∀ j,MeasurableSingletonClass (Ac j)]
    [∀ j,NormedAddCommGroup (Tc j)] [∀ j,NormedSpace ℝ (Tc j)] [∀ j,FiniteDimensional ℝ (Tc j)]
    [∀ j,MeasurableSpace (Tc j)] [∀ j,BorelSpace (Tc j)] [∀ j,SecondCountableTopology (Tc j)]

open OriginalMixedStarMaps OriginalMixedStarArms OriginalMixedStarJet OriginalMixedStarRows OriginalChartStrictness

set_option maxHeartbeats 2200000 in
/-- Actual whole-cylinder regular densities for the original nonsquared mixed star. Independent affine-pushforward pin restrictions and central restriction each retain their normalization; the conclusion includes L1, some L1+epsilon and a positive-power L1 translation modulus for every selected original cylinder. -/
theorem pieces {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [HasBesicovitchCovering Y]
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
    {ι:Type*} [Countable ι] (U:ι→Submodule ℝ F) (whole:ι) (ut:U whole=⊤) (h:ι→ℝ) (hw:h whole=0) (hp:∀ i,i≠whole → 0<h i)
    (t r:ℝ) (big:((n+1:ℕ):ℝ)<t) (src:∀ i,∃ x∈O,t≤rk (fderiv ℝ G x) (U i)+h i)
    (lo:∀ M i,dim (M.comp e.toContinuousLinearMap)≤rk M (U i)+h i)
    (att:∀ M,∃ i,dim (M.comp e.toContinuousLinearMap)=rk M (U i)+h i)
    (loJ:∀ M i,joint (M.comp e.toContinuousLinearMap)≤rk M (U i)+h i)
    (attJ:∀ M,∃ i,joint (M.comp e.toContinuousLinearMap)=rk M (U i)+h i)
    (mPin:Fin (n+1)→Measure F) [∀ i,IsFiniteMeasure (mPin i)]
    (nullPin:∀ i x δ,0<δ → OriginalPinProductNull.familyNull (mPin i) (ball x δ))
    (c:Fin (n+1)→ℝ≥0) (center:ℝ≥0):
    let E:=RealStopGeometry.eval ec
    let ν:=(addressLaw p).map (RealStopGeometry.eval code)
    let ξ:=(addressLaw p').map E
    let U₀:=fun i:Fin (n+1)=>(S i) ⁻¹' O
    let ρ:=(ξ.restrict (e ⁻¹' O)).map (G ∘ e)
    let pins':=fun i:Fin (n+1)=>(c i • (mPin i).restrict (U₀ i)).map (G ∘ (S i))
    ν.map group=Measure.pi mPin → OriginalPinProductNull.familyNull (ξ.map e) O →
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint → exactLocal ξ r → exactLocal ρ t →
    ∀ᵐ u ∂Measure.pi pins',let g:=OriginalLengthStarJet.output edge u
      ((center • ρ).map g≪volume) ∧ (∃ Z:Set (Rect Ac),
        (center • ρ).map g=Measure.sum (fun w:{w:Sync Ac // First Z w}=>center • (((addressLaw p').restrict (fibre w.val)).map (fun z=>g (G (e (E z)))))) ∧
        ∀ w:{w:Sync Ac // First Z w},Regular (center • (((addressLaw p').restrict (fibre w.val)).map (fun z=>g (G (e (E z))))))) ∧
      ∀ᵐ y ∂(center • ρ).map g,exactLocal (condDistrib id g (center • ρ) y) (t-(n+1:ℕ)):=by
  classical
  intro E ν ξ U₀ ρ pins' grouped nullC grid gridJ sd ed
  let A':(∀ i,T i)≃ᵐ(Fin (n+1)→F):=group.toHomeomorph.toMeasurableEquiv
  let η:=Measure.pi (fun i=>c i • (mPin i).restrict (U₀ i))
  let ν₀:=η.map A'.symm
  let Φ:=fun i:Fin (n+1)=>G ∘ (S i)
  have install:=OriginalPinGrouping.install mPin U₀ (fun i=>oO.measurableSet.preimage (S i).continuous.measurable) c A' ν grouped Φ (fun i=>mg.comp (S i).continuous.measurable)
  have aa:=OriginalLengthStarLaw.law p pos L b code mc rec d hm hd hD hmax pad hL hR rad full p' Lc bc ec mec cec er dc pc lc hDc maxc hm' hd' hRc cr
    e group O oO con ne G mg an S sa edge rank dim joint hsc hscJ hi hj U whole ut h hw hp t r big src lo att loJ attJ mPin nullPin ν₀ install.1 grouped install.2.2.1 nullC grid gridJ sd ed
  have eq:ν₀.map (pins G (fun i=>S i) ∘ group)=Measure.pi pins':=install.2.2.2
  rw [←eq]
  filter_upwards [aa] with u hu
  have mf:Measurable (OriginalLengthStarJet.output edge u):=(OriginalLengthStarMaps.out edge).comp measurable_prodMk_left
  have norm:=OriginalStarNormalize.good ρ center _ mf volume hu.1 (hu.2.2.mono fun _ h=>h.1)
  obtain ⟨Z,pieces,reg⟩:=hu.2.1
  refine ⟨norm.1,⟨Z,?_,fun w=>OriginalLengthStarNormalize.regular _ center (reg w)⟩,norm.2⟩
  rw [Measure.map_smul,pieces]
  ext N mN
  simp only [Measure.smul_apply,Measure.sum_apply _ mN,ENNReal.smul_def,smul_eq_mul,ENNReal.tsum_mul_left]
  rfl
#print axioms pieces
end ConditionalPowers.OriginalPhysicalLengthStar
