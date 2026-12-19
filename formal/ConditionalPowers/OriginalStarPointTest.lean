import ConditionalPowers.InvertibleFrames
import ConditionalPowers.StoppedAffineProduct
import ConditionalPowers.OriginalPinStoppedAverage
import ConditionalPowers.OriginalPinCompactBand
import ConditionalPowers.OriginalPinPhysicalSource
import ConditionalPowers.PinSlabAddress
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
namespace ConditionalPowers.OriginalStarPointTest
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail RealStopGeometry
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
open PhysicalSimilarityCriterion FirstGoodCylinders
variable {J:Type*} [Fintype J] [DecidableEq J] {Ac Tc:J→Type*}
    [∀ j,Fintype (Ac j)] [∀ j,MeasurableSpace (Ac j)] [∀ j,MeasurableSingletonClass (Ac j)]
    [∀ j,NormedAddCommGroup (Tc j)] [∀ j,NormedSpace ℝ (Tc j)] [∀ j,FiniteDimensional ℝ (Tc j)]
    [∀ j,MeasurableSpace (Tc j)] [∀ j,BorelSpace (Tc j)] [∀ j,SecondCountableTopology (Tc j)]
set_option maxHeartbeats 1600000 in
/-- At a genuine regular pair, the stopped-frame orbit alone needs the source dimension gain. The output is an actual open pin neighborhood and a whole original rectangular prefix about the address, on which the weighted-word test holds. Both persist for every positive error threshold. -/
theorem point {s:ℕ} [MeasurableSpace (F→L[ℝ]V s)] [BorelSpace (F→L[ℝ]V s)] [∀ j,TopologicalSpace (Ac j)] [∀ j,DiscreteTopology (Ac j)]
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
    (mP:∀ y,Measurable (fun a=>P (a,y))) (Ω:Set (V s)) (co:IsCompact Ω) (hn:∀ θ∈Ω,θ≠0):
    let E:=RealStopGeometry.eval ec
    let ν:=(addressLaw p).map (RealStopGeometry.eval code)
    let ξ:=(addressLaw p').map E
    ∃ (φ:SchwartzMap (V s) ℝ) (g:SchwartzMap (V s) ℂ),(∫ x,φ x)=1 ∧ HasCompactSupport (g:V s→ℂ) ∧
      (∀ t,‖t‖<1/4 ∨ 1<‖t‖ → g t=0) ∧ ∀ (a:∀ i,T i) (z:Addr Ac) (U:Set ((∀ i,T i)×(∀ j,Tc j))),IsOpen U → (a,E z)∈U →
      ContDiffOn ℝ 1 P U → ContDiffOn ℝ 1 dP U →
      (∀ b y,(b,y)∈U → HasFDerivAt (fun t=>f (b,t)) ((P (b,y)).comp e.toContinuousLinearMap) y) →
      (∀ b y,(b,y)∈U → HasFDerivAt (fun t=>P (t,y)) (dP (b,y)) b) →
      (∀ᶠ q in 𝓝 (a,E z),Surjective (P q) ∧ ∀ i:Fin s,∃ v:(∀ i,T i),row (dP q v) i∉(P q).toLinearMap.dualMap.range ∧ ∀ j:Fin s,j≠i → row (dP q v) j=0) →
      (let Γ:=closure (frames Lc dc pc)
       let core:=(fun B=> (P (a,E z)).comp (e.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap))) '' Γ
       OriginalPinPhysicalNeighborhood.Around ξ e.toContinuousLinearMap g Ω core) →
      ∀ W:Set (Addr Ac),IsOpen W → z∈W → ∃ (V':Set (∀ i,T i)) (v:Rect Ac),IsOpen V' ∧ a∈V' ∧ z∈rectangle v ∧ rectangle v⊆W ∧
        ∀ δ:ℝ,0<δ → ∀ᵐ b ∂ν.restrict V',Test p' (fun j l y=>bc j l+Lc j l y) ec v (fun y=>f (b,y)) dc pc hm' hd' φ δ:=by
  classical
  intro E ν ξ
  let Γ:=closure (frames Lc dc pc)
  have cpΓ:IsCompact Γ:=NormalizedWordOperator.compact Lc dc pc lc
  letI:CompactSpace Γ:=isCompact_iff_compactSpace.mp cpΓ
  obtain ⟨_,C,hC,inter⟩:=OriginalPinFrameOrbit.family e Lc dc pc lc hDc maxc
  let Z:=((∀ i,T i)×(∀ j,Tc j))×Γ
  obtain ⟨φ,g,one,cg,supp,criterion⟩:=OriginalPinOpenCellTest.local_test (I:=I) (A:=A) (T:=T) (J:=J) (Ac:=Ac) (Tc:=Tc) (F:=F) (Z:=Z) (s:=s)
  refine ⟨φ,g,one,cg,supp,?_⟩
  intro a z U op at0 cp cd df dp near gain W ow zw
  obtain ⟨_,_,ρ,_,comp,geom,shrink⟩:=OriginalStarCompactChart.localize a (E z) U op at0 P dP cp.continuousOn near C hC
  let K: Set Z:=(closedBall a ρ×ˢclosedBall (E z) ρ)×ˢ(univ:Set Γ)
  let P₀:=fun t:Z=>P t.1
  let D₀:=fun t:Z=>dP t.1
  let C₀:=fun t:Z=>C t.2
  have inU:MapsTo (fun t:Z=>t.1) K U:=fun q hq=>(geom q hq).1
  have cp':ContinuousOn P₀ K:=cp.continuousOn.comp continuous_fst.continuousOn inU
  have cd':ContinuousOn D₀ K:=cd.continuousOn.comp continuous_fst.continuousOn inU
  obtain ⟨Kp,Kc,kp,kc,smooth⟩:=OriginalStarSmoothPatch.shrink a E cec z U op at0 e.toContinuousLinearMap f P dP cp cd df dp
  let core:=range (fun w:Γ=>(P (a,E z)).comp (C w).toContinuousLinearMap)
  have same (B:(∀ j,Tc j)→L[ℝ](∀ j,Tc j)) (C':F≃L[ℝ]F)
      (h:C'.toContinuousLinearMap.comp e.toContinuousLinearMap=e.toContinuousLinearMap.comp B):
      C'.toContinuousLinearMap=e.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap):=by
    ext y;obtain ⟨x,rfl⟩:=e.surjective y
    have v:=congrArg (fun A:((∀ j,Tc j)→L[ℝ]F)=>A x) h
    change C' (e x)=e (B (e.symm (e x)));rw [e.symm_apply_apply];exact v
  have ceq:core=(fun B=> (P (a,E z)).comp (e.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap))) '' Γ:=by
    ext Q;constructor
    · rintro ⟨w,rfl⟩;exact ⟨w.val,w.property,by dsimp only;rw [same _ _ (inter w)]⟩
    · rintro ⟨w,hw,rfl⟩;exact ⟨⟨w,hw⟩,by dsimp only;rw [same _ _ (inter ⟨w,hw⟩)]⟩
  have around:OriginalPinPhysicalNeighborhood.Around ξ e.toContinuousLinearMap g Ω core:=ceq ▸ gain
  obtain ⟨O,openO,inc,test⟩:=criterion p pos L b code mc rec d hm hd hD hmax pad hL hR rad full K comp Ω co hn P₀ D₀ C₀ cp' cd'
    (hC.comp continuous_snd).continuousOn (fun q hq=>(geom q hq).2.1) (fun q hq=>(geom q hq).2.2) p' Lc bc ec mec er dc pc lc Dc hDc maxc m' hm' hd' Rc hRc cr e f mf
    (fun y b=>P (b,y)) (fun y b=>dP (b,y)) Kp kp core around
  obtain ⟨ε,hε,_,loc⟩:=shrink O openO inc
  obtain ⟨v,V',r,o,mem,side,hz,source,hr,dd,dl,diff,lip⟩:=smooth ε hε
  obtain ⟨n,inside,inner⟩:=OriginalOpenRectangles.shrink z (rectangle v∩W) ((OriginalOpenRectangles.opened v).inter ow) ⟨hz,zw⟩
  let v':=OriginalOpenRectangles.atDepth z n
  have sub:rectangle v'⊆rectangle v:=fun t ht=>(inner ht).1
  refine ⟨V',v',o,mem,inside,(fun t ht=>(inner ht).2),test v' V' o.measurableSet Kc r kc hr (fun t _=>mP (E t))
    (fun b hb t ht=>dd b hb t (sub ht)) (fun b hb t ht=>dl b hb t (sub ht)) (fun t ht=>diff t (sub ht)) (fun t ht=>lip t (sub ht)) ?_⟩
  intro t ht B hB C' hf b' hb
  let w:Γ:=⟨B,subset_closure hB⟩
  have eq:C'=C w:=by ext y;exact congrArg (fun M:F→L[ℝ]F=>M y) ((same _ _ hf).trans (same _ _ (inter w)).symm)
  obtain ⟨inK,inO⟩:=loc b' (side hb) (E t) (source (sub ht)) w
  exact ⟨((b',E t),w),inK,rfl,rfl,eq,inO⟩
#print axioms point
end ConditionalPowers.OriginalStarPointTest
