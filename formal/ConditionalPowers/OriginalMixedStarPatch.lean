import ConditionalPowers.OriginalMixedStarJet
import ConditionalPowers.OriginalMixedStarRanks
import ConditionalPowers.OriginalStarBorelPairs
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function Filter Topology
namespace ConditionalPowers.OriginalMixedStarPatch
open OriginalMixedStarArms OriginalMixedStarRows OriginalMixedStarJet OriginalStarMotion OriginalStarRows OriginalStarPatchMotion OriginalChartStrictness PhysicalJointRows
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
local instance completeY:CompleteSpace Y:=FiniteDimensional.complete ℝ Y
set_option maxHeartbeats 1600000 in
/-- Original mixed star on a genuine collision-free pin/centre rectangle: its differential and pin derivative are constructed, and the source tests at every subspace plus open isolated row motion hold at almost every JOINT pair. -/
theorem patch {n:ℕ} {ι:Type*} [Countable ι] (μ:Fin (n+1)→Measure X) [∀ i,IsFiniteMeasure (μ i)] (ξ:Measure X) [IsFiniteMeasure ξ]
    (U:Fin (n+1)→Set X) (op:∀ i,IsOpen (U i)) (ne:∀ i,(U i).Nonempty) (null:∀ i,OriginalPinProductNull.familyNull (μ i) (U i))
    (O B:Set X) (oO:IsOpen O) (con:IsPreconnected O) (oB:IsOpen B) (inB:B⊆O) (G:X→Y) (an:AnalyticOnNhd ℝ G O) (T:Fin (n+1)→X≃ₜX)
    (ana:∀ i,AnalyticOnNhd ℝ (T i) (U i)) (sub:∀ i,T i '' U i⊆O) (arm:Fin (n+1)→Arm Y)
    (sep:∀ x∈B,∀ i z,z∈U i → G x≠G (T i z))
    (V:ι→Submodule ℝ X) (whole:ι) (top':V whole=⊤) (h:ι→ℝ) (hw:h whole=0) (pos:∀ i,i≠whole → 0<h i)
    (t:ℝ) (big:((n+1:ℕ):ℝ)<t) (source:∀ᵐ x ∂ξ.restrict B,∀ i,t≤rk (fderiv ℝ G x) (V i)+h i)
    (dim:(X→L[ℝ](Fin (n+1)→ℝ))→ℝ) (joint:(X→L[ℝ](Option (Fin (n+1))→ℝ))→ℝ)
    (lo:∀ M i,dim M≤rk M (V i)+h i) (att:∀ M,∃ i,dim M=rk M (V i)+h i) (attJ:∀ M,∃ i,joint M=rk M (V i)+h i):
    let W:=(univ.pi U)×ˢB
    let P:=matrix arm G (fun i=>T i)
    let D:=pinDer arm G (fun i=>T i)
    let mot:=fun q=>Surjective (P q) ∧ ∀ i:Fin (n+1),∃ z:Fin (n+1)→X,row (D q z) i∉(P q).toLinearMap.dualMap.range ∧ ∀ j:Fin (n+1),j≠i → row (D q z) j=0
    ContDiffOn ℝ 1 P W ∧ ContDiffOn ℝ 1 D W ∧
      ∀ᵐ q ∂((Measure.pi μ).restrict (univ.pi U)).prod (ξ.restrict B), q∈W ∧ (∀ᶠ z in 𝓝 q,mot z) ∧
        dim ((EuclideanTailCap.supMap (n+1)).comp (P q))=n+1 ∧
        ∀ (ℓ:X→L[ℝ]ℝ) (w:X),P q w=0 → ℓ w≠0 → ((n+1:ℕ):ℝ)<joint (join ((EuclideanTailCap.supMap (n+1)).comp (P q)) ℓ):=by
  classical
  intro W P D mot
  have pinopen:IsOpen (univ.pi U):=isOpen_set_pi finite_univ (fun i _=>op i)
  have oW:IsOpen W:=pinopen.prod oB
  have jet (q) (hq:q∈W):AnalyticAt ℝ P q ∧ AnalyticAt ℝ D q:=OriginalMixedStarJet.analytic arm G (fun i=>T i) q
    (fun i=>ana i _ (hq.1 i (mem_univ _))) (fun i=>an _ (sub i ⟨_,hq.1 i (mem_univ _),rfl⟩)) (an _ (inB hq.2)) (fun i=>sep _ hq.2 i _ (hq.1 i (mem_univ _)))
  have ap:AnalyticOnNhd ℝ P W:=fun q hq=>(jet q hq).1
  have ad:AnalyticOnNhd ℝ D W:=fun q hq=>(jet q hq).2
  have cp:=ap.contDiffOn (n:=1) oW.uniqueDiffOn
  have cd:=ad.contDiffOn (n:=1) oW.uniqueDiffOn
  refine ⟨cp,cd,?_⟩
  let ν:=(Measure.pi μ).restrict (univ.pi U)
  let J:=fun q:(Fin (n+1)→X)×X=>fderiv ℝ G q.2
  have cj:ContinuousOn J W:=(an.fderiv_of_isOpen oO).continuousOn.comp continuous_snd.continuousOn (fun _ h=>inB h.2)
  have eqder (q) (hq:q∈W):fderiv ℝ (fun v=>P (v,q.2)) q.1=D q:=(OriginalMixedStarJet.actual arm G _ q (jet q hq).1).fderiv
  have struc (q) (hq:q∈W):∀ i j:Fin (n+1),∀ u:Fin (n+1)→X,row (D q (Pi.single i (u i))) j=if j=i then row (D q u) j else 0:=by
    rw [←eqder q hq]
    refine OriginalPinSeparatedRows.identity (fun i z=>R (arm i) G q.2 (T i z)) q.1 ?_
    intro i
    let A:X→X×X:=fun v=>(v,q.2)
    have aa:AnalyticAt ℝ A (q.1 i):=analyticAt_id.prod analyticAt_const
    exact ((OriginalMixedStarRows.analytic (arm i) G (T i) _ _ (ana i _ (hq.1 i (mem_univ _))) (an _ (sub i ⟨_,hq.1 i (mem_univ _),rfl⟩)) (an _ (inB hq.2)) (sep _ hq.2 i _ (hq.1 i (mem_univ _)))).comp (f:=A) aa).differentiableAt
  have section':∀ᵐ x ∂ξ.restrict B,∀ᵐ a ∂ν,(a,x)∈W ∧ (a,x)∈interior {q|mot q} ∧ ∀ i,rk (P (a,x)) (V i)=min (n+1) (rk (J (a,x)) (V i)):=by
    filter_upwards [source,ae_restrict_mem oB.measurableSet] with x src hx
    have r:=OriginalMixedStarRanks.ranks μ U op ne null O oO con G an T ana sub arm V x (inB hx) (sep x hx)
    have g:=OriginalMixedStarGeneric.generic μ U op ne null O oO con G an T ana sub arm x (inB hx) (sep x hx) V whole top' h hw pos t big src dim joint lo att attJ
    filter_upwards [r,g,ae_restrict_mem (μ:=Measure.pi μ) pinopen.measurableSet] with a ranks generic ha
    have mem:(a,x)∈W:=⟨ha,hx⟩
    refine ⟨mem,mem_interior_iff_mem_nhds.mpr ?_,ranks⟩
    apply OriginalPinOpenMotion.patch P D (a,x) (jet _ mem).1.continuousAt (jet _ mem).2.continuousAt generic.1 (by filter_upwards [oW.mem_nhds mem] with z hz using struc z hz)
    intro i;obtain ⟨v,out,_⟩:=generic.2.2.2 i
    exact ⟨v,eqder _ mem ▸ out⟩
  have joint':=OriginalStarBorelPairs.joint ν (ξ.restrict B) W {q|mot q} oW P J cp.continuousOn cj V (n+1) section'
  have aSrc:∀ᵐ q ∂ν.prod (ξ.restrict B),∀ i,t≤rk (J q) (V i)+h i:=Measure.quasiMeasurePreserving_snd.ae source
  filter_upwards [joint',aSrc] with q hq src
  have st:=OriginalStarRankToSource.strict (ContinuousLinearEquiv.refl ℝ X) (P q) (J q) V whole top' h hw pos t big src hq.2.2 dim joint lo att attJ
  exact ⟨hq.1,mem_interior_iff_mem_nhds.mp hq.2.1,by simpa using st.2.1,by simpa using st.2.2⟩
#print axioms patch
end ConditionalPowers.OriginalMixedStarPatch
