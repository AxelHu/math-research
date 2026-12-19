import ConditionalPowers.InvertibleFrames
import ConditionalPowers.StoppedAffineProduct
import ConditionalPowers.OriginalPinStoppedAverage
import ConditionalPowers.OriginalPinCompactBand
import ConditionalPowers.OriginalPinPhysicalSource
import ConditionalPowers.PinSlabAddress
import ConditionalPowers.OriginalStoppedOrbitStrict
import ConditionalPowers.OriginalStarPointTest
import ConditionalPowers.OriginalPinOpenCellTest
import ConditionalPowers.OriginalStarCompactChart
import ConditionalPowers.OriginalStarRectangle
import ConditionalPowers.OriginalStarSmoothPatch
import ConditionalPowers.OriginalPinFrameOrbit
import ConditionalPowers.OriginalPinParameterTest
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Function Real Metric Topology
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalStarSourceTest
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail RealStopGeometry
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
open PhysicalSimilarityCriterion FirstGoodCylinders PhysicalJointRows
variable {J:Type*} [Fintype J] [DecidableEq J] {Ac Tc:J→Type*}
    [∀ j,Fintype (Ac j)] [∀ j,MeasurableSpace (Ac j)] [∀ j,MeasurableSingletonClass (Ac j)]
    [∀ j,NormedAddCommGroup (Tc j)] [∀ j,NormedSpace ℝ (Tc j)] [∀ j,FiniteDimensional ℝ (Tc j)]
    [∀ j,MeasurableSpace (Tc j)] [∀ j,BorelSpace (Tc j)] [∀ j,SecondCountableTopology (Tc j)]
set_option maxHeartbeats 1600000 in
/-- At a genuine regular pair, the stopped-frame orbit alone needs the source dimension gain. The output is an actual open pin neighborhood and a whole original rectangular prefix about the address, on which the weighted-word test holds. Both persist for every positive error threshold. -/
theorem source {s:ℕ} [MeasurableSpace (F→L[ℝ]V s)] [BorelSpace (F→L[ℝ]V s)] [∀ j,TopologicalSpace (Ac j)] [∀ j,DiscreteTopology (Ac j)]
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
    (e:(∀ j,Tc j)≃L[ℝ]F) (f:(∀ i,T i)×(∀ j,Tc j)→V s) (mf:Measurable f)
    (P:((∀ i,T i)×(∀ j,Tc j))→F→L[ℝ]V s) (dP:((∀ i,T i)×(∀ j,Tc j))→(∀ i,T i)→L[ℝ](F→L[ℝ]V s))
    (mP:∀ y,Measurable (fun a=>P (a,y)))
    (hs:0<s) (hdim:s<Module.finrank ℝ F)
    (dim:((∀ j,Tc j)→L[ℝ](Fin s→ℝ))→ℝ) (joint:((∀ j,Tc j)→L[ℝ](Option (Fin s)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun M:F→L[ℝ]V s=>dim ((EuclideanTailCap.supMap s).comp (M.comp e.toContinuousLinearMap)))
    (hscJ:LowerSemicontinuous fun q:(F→L[ℝ]V s)×Metric.sphere (0:F) 1=>joint ((join ((EuclideanTailCap.supMap s).comp q.1) (innerSL ℝ q.2.val)).comp e.toContinuousLinearMap))
    (hi:∀ M B,B∈closure (frames Lc dc pc) → dim (M.comp B)=dim M)
    (hj:∀ M B,B∈closure (frames Lc dc pc) → joint (M.comp B)=joint M):
    let E:=RealStopGeometry.eval ec
    let ν:=(addressLaw p).map (RealStopGeometry.eval code)
    let ξ:=(addressLaw p').map E
    DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    ∃ (φ:SchwartzMap (V s) ℝ),(∫ x,φ x)=1 ∧ ∀ (a:∀ i,T i) (z:Addr Ac) (U:Set ((∀ i,T i)×(∀ j,Tc j))),IsOpen U → (a,E z)∈U →
      ContDiffOn ℝ 1 P U → ContDiffOn ℝ 1 dP U →
      (∀ b y,(b,y)∈U → HasFDerivAt (fun t=>f (b,t)) ((P (b,y)).comp e.toContinuousLinearMap) y) →
      (∀ b y,(b,y)∈U → HasFDerivAt (fun t=>P (t,y)) (dP (b,y)) b) →
      (∀ᶠ q in 𝓝 (a,E z),Surjective (P q) ∧ ∀ i:Fin s,∃ v:(∀ i,T i),row (dP q v) i∉(P q).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (dP q v) j=0) →
      dim ((EuclideanTailCap.supMap s).comp ((P (a,E z)).comp e.toContinuousLinearMap))=s →
      (∀ (ℓ:F→L[ℝ]ℝ) (w:F),P (a,E z) w=0 → ℓ w≠0 →
        (s:ℝ)<joint ((join ((EuclideanTailCap.supMap s).comp (P (a,E z))) ℓ).comp e.toContinuousLinearMap)) →
      ∀ W:Set (Addr Ac),IsOpen W → z∈W → ∃ (V':Set (∀ i,T i)) (v:Rect Ac),IsOpen V' ∧ a∈V' ∧ z∈rectangle v ∧ rectangle v⊆W ∧
        ∀ δ:ℝ,0<δ → ∀ᵐ b ∂ν.restrict V',Test p' (fun j l y=>bc j l+Lc j l y) ec v (fun y=>f (b,y)) dc pc hm' hd' φ δ:=by
  classical
  intro E ν ξ grid gridJ
  let Ω:Set (V s):=closedBall 0 1 \ ball 0 (1/4)
  have compΩ:IsCompact Ω:=(isCompact_closedBall _ _).diff isOpen_ball
  have nonzero (v:V s) (hv:v∈Ω):v≠0:=by rintro rfl;exact hv.2 (mem_ball_self (by norm_num))
  obtain ⟨φ,g,unit,cg,away,test⟩:=OriginalStarPointTest.point p pos L b code mc rec d hm hd hD hmax pad hL hR rad full p' Lc bc ec mec cec er dc pc lc hDc maxc hm' hd' hRc cr e f mf P dP mP Ω compΩ nonzero
  have gg (θ:V s) (hn:θ∉Ω):g θ=0:=by
    apply away;by_cases h:θ∈ball (0:V s) (1/4)
    · exact Or.inl (by simpa only [mem_ball,dist_zero_right] using h)
    · exact Or.inr (lt_of_not_ge (fun hz=>hn ⟨by simpa only [mem_closedBall,dist_zero_right] using hz,h⟩))
  refine ⟨φ,unit,?_⟩
  intro a z U op at0 cp cd df dp geom full' strict W ow zw
  apply test a z U op at0 cp cd df dp geom _ W ow zw
  let P₀:=P (a,E z)
  let B₀:=P₀.comp e.toContinuousLinearMap
  let Γ:=closure (frames Lc dc pc)
  let Q:=fun C:((∀ j,Tc j)→L[ℝ](∀ j,Tc j))=>(P₀.comp (e.toContinuousLinearMap.comp (C.comp e.symm.toContinuousLinearMap)))
  have cQ:Continuous Q:=continuous_const.clm_comp (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  have sur:Surjective P₀:=(mem_of_mem_nhds geom).1
  have all (C) (hc:C∈Γ):Surjective (Q C):=sur.comp (e.surjective.comp ((InvertibleFrames.bijective Lc dc pc lc hDc maxc C hc).2.comp e.symm.surjective))
  have eq:B₀.comp e.symm.toContinuousLinearMap=P₀:=by ext y;simp [B₀]
  have ker (w:F):B₀ (e.symm w)=P₀ w:=by simp [B₀]
  obtain ⟨d0,d1⟩:=OriginalStoppedOrbitStrict.orbit e B₀ Lc dc pc lc hDc maxc dim joint hi hj full'
    (fun ℓ w hw nz=>by rw [eq];exact strict ℓ w ((ker w) ▸ hw) nz)
  have maps (B:(∀ j,Tc j)→L[ℝ](∀ j,Tc j)):B₀.comp (B.comp e.symm.toContinuousLinearMap)=Q B:=rfl
  have inc:Q '' Γ⊆(fun C=>B₀.comp (C.comp e.symm.toContinuousLinearMap)) '' Γ:=by
    rintro _ ⟨C,hC,rfl⟩;exact ⟨C,hC,maps C⟩
  apply OriginalPinPhysicalNeighborhood.source hs p' Lc bc ec mec er dc lc hm' hd' hDc maxc pc Rc hRc cr e.toContinuousLinearMap 1 zero_le_one g cg Ω compΩ.isClosed.measurableSet
    (fun _ h=>h.1) gg (Q '' Γ) ((NormalizedWordOperator.compact Lc dc pc lc).image cQ)
    (by rintro _ ⟨C,hC,rfl⟩;exact all C hC) hdim dim joint hsc hscJ (fun M hM=>d0 M (inc hM)) (fun M hM=>d1 M (inc hM)) hi hj grid gridJ
#print axioms source
end ConditionalPowers.OriginalStarSourceTest
