import ConditionalPowers.InvertibleFrames
import ConditionalPowers.StoppedAffineProduct
import ConditionalPowers.OriginalPinStoppedAverage
import ConditionalPowers.OriginalPinCompactBand
import ConditionalPowers.OriginalPinPhysicalSource
import ConditionalPowers.PinSlabAddress
import ConditionalPowers.OriginalPointTransfer
import ConditionalPowers.OriginalStarSourceTest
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
open ProbabilityTheory MeasureTheory Set Filter Function Real Metric Topology
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalRestrictedStarLaw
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
set_option maxHeartbeats 1600000 in
/-- Actual pin law may be any finite measure absolutely continuous with respect to the original independent affine source. In particular, normalized open restrictions and reweighted cylinder laws need their analytic genericity only on their own support. -/
theorem law {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X] [SecondCountableTopology X] [HasBesicovitchCovering X]
    [StandardBorelSpace (∀ j,Tc j)] [HasBesicovitchCovering (∀ j,Tc j)]
    {s:ℕ} [MeasurableSpace (F→L[ℝ]V s)] [BorelSpace (F→L[ℝ]V s)] [∀ j,TopologicalSpace (Ac j)] [∀ j,DiscreteTopology (Ac j)] [∀ j,BorelSpace (Ac j)] [∀ j,Nonempty (Ac j)]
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
    (e:(∀ j,Tc j)≃L[ℝ]F) (G:(∀ j,Tc j)→X) (mG:Measurable G) (O:Set (∀ j,Tc j)) (oO:IsOpen O) (hLG:LocallyLipschitzOn O G)
    (f:(∀ i,T i)×X→V s) (mf:Measurable f) (K:Set X) (oK:IsOpen K) (hf:∀ a,LocallyLipschitzOn K (fun y=>f (a,y)))
    (P:((∀ i,T i)×(∀ j,Tc j))→F→L[ℝ]V s) (dP:((∀ i,T i)×(∀ j,Tc j))→(∀ i,T i)→L[ℝ](F→L[ℝ]V s))
    (mP:∀ y,Measurable (fun a=>P (a,y)))
    (hs:0<s) (hdim:s<Module.finrank ℝ F)
    (dim:((∀ j,Tc j)→L[ℝ](Fin s→ℝ))→ℝ) (joint:((∀ j,Tc j)→L[ℝ](Option (Fin s)→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun M:F→L[ℝ]V s=>dim ((EuclideanTailCap.supMap s).comp (M.comp e.toContinuousLinearMap)))
    (hscJ:LowerSemicontinuous fun q:(F→L[ℝ]V s)×Metric.sphere (0:F) 1=>joint ((join ((EuclideanTailCap.supMap s).comp q.1) (innerSL ℝ q.2.val)).comp e.toContinuousLinearMap))
    (hi:∀ M B,B∈closure (frames Lc dc pc) → dim (M.comp B)=dim M)
    (hj:∀ M B,B∈closure (frames Lc dc pc) → joint (M.comp B)=joint M) (t r:ℝ) (ν₀:Measure (∀ i,T i)) [IsFiniteMeasure ν₀]:
    let E:=RealStopGeometry.eval ec
    let ν:=(addressLaw p).map (RealStopGeometry.eval code)
    let ξ:=(addressLaw p').map E
    let μ:=addressLaw p'
    let A₀:=E ⁻¹' O
    let ρ:=(ξ.restrict O).map G
    ν₀≪ν → DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    (∀ᵐ y ∂ρ,y∈K) → exactLocal ξ r → exactLocal ρ t →
    (∀ᵐ q ∂ν₀.prod (μ.restrict A₀), let a:=q.1;let z:=q.2;∃ U:Set ((∀ i,T i)×(∀ j,Tc j)),IsOpen U ∧ (a,E z)∈U ∧
      ContDiffOn ℝ 1 P U ∧ ContDiffOn ℝ 1 dP U ∧
      (∀ b y,(b,y)∈U → HasFDerivAt (fun t=>f (b,G t)) ((P (b,y)).comp e.toContinuousLinearMap) y) ∧
      (∀ b y,(b,y)∈U → HasFDerivAt (fun t=>P (t,y)) (dP (b,y)) b) ∧
      (∀ᶠ q in 𝓝 (a,E z),Surjective (P q) ∧ ∀ i:Fin s,∃ v:(∀ i,T i),row (dP q v) i∉(P q).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (dP q v) j=0) ∧
      dim ((EuclideanTailCap.supMap s).comp ((P (a,E z)).comp e.toContinuousLinearMap))=s ∧
      (∀ (ℓ:F→L[ℝ]ℝ) (w:F),P (a,E z) w=0 → ℓ w≠0 →
        (s:ℝ)<joint ((join ((EuclideanTailCap.supMap s).comp (P (a,E z))) ℓ).comp e.toContinuousLinearMap))) →
    ∀ᵐ a ∂ν₀,
      (∃ S:Set (Rect Ac),ρ.map (fun y=>f (a,y))=Measure.sum (fun w:{w:Sync Ac // First S w}=>((μ.restrict (fibre w.val)).map (fun z=>f (a,G (E z))))) ∧
        ∀ w:{w:Sync Ac // First S w},Regular ((μ.restrict (fibre w.val)).map (fun z=>f (a,G (E z))))) ∧
      ∀ᵐ y ∂ρ.map (fun y=>f (a,y)),exactLocal (condDistrib id (fun t=>f (a,t)) ρ y) (t-s) ∧
        exactLocal (condDistrib id (fun x=>f (a,G x)) (ξ.restrict O) y) (r-s):=by
  classical
  intro E ν ξ μ A₀ ρ ac grid gridJ car ed rhoED generic
  have mF:Measurable (fun q:(∀ i,T i)×(∀ j,Tc j)=>f (q.1,G q.2)):=mf.comp (measurable_fst.prodMk (mG.comp measurable_snd))
  obtain ⟨φ,unit,test⟩:=OriginalStarSourceTest.source p pos L b code mc rec d hm hd hD hmax pad hL hR rad full p' Lc bc ec mec cec er dc pc lc hDc maxc hm' hd' hRc cr e _ mF P dP mP hs hdim dim joint hsc hscJ hi hj grid gridJ
  have radius (i:J) (w:ℕ→Ac i):‖ec i w‖≤Rc:=by
    let z:Addr Ac:=Function.update (fun j _=>pc j) i w
    have hz:z i=w:=Function.update_self _ _ _
    have h:=norm_le_pi_norm (fun j=>ec j (z j)) i
    rw [hz] at h;exact h.trans (cr z)
  have diam (i:J) (x y:ℕ→Ac i):dist (ec i x) (ec i y)≤2*Rc:=by
    rw [dist_eq_norm];exact (norm_sub_le _ _).trans ((add_le_add (radius i x) (radius i y)).trans_eq (two_mul _).symm)
  have step (i:J) (l:Ac i) (x y:Tc i):dist (bc i l+Lc i l x) (bc i l+Lc i l y)≤exp (-dc i l)*dist x y:=by
    rw [dist_add_left,dist_eq_norm,←map_sub,lc,dist_eq_norm]
  apply OriginalPointTransfer.localized p' dc pc (Dc+1) m' (2*Rc) (by linarith) hm' (by positivity)
    (fun i l=>(maxc i l).trans (by linarith)) hd' ec diam (fun i l y=>bc i l+Lc i l y) (fun i l=>measurable_const.add (Lc i l).measurable) step er
    G mG O oO hLG ν₀ (fun a y=>f (a,y)) (fun a=>mf.comp measurable_prodMk_left) K oK hf φ unit t r car ed rhoED
  have openW:IsOpen A₀:=oO.preimage cec
  have carried:∀ᵐ q ∂ν₀.prod (μ.restrict A₀),q.2∈A₀:=Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem openW.measurableSet)
  filter_upwards [generic,carried] with q hq hmem
  obtain ⟨U,ou,inU,cp,cd,df,dp,ge,fu,st⟩:=hq
  obtain ⟨V',v,oV,inV,hv,sub,good⟩:=test q.1 q.2 U ou inU cp cd df dp ge fu st A₀ openW hmem
  exact ⟨V',v,oV,inV,hv,sub,fun δ hd=>(ac.restrict V').ae_le (good δ hd)⟩
#print axioms law
end ConditionalPowers.OriginalRestrictedStarLaw
