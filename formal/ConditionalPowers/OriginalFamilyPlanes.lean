import ConditionalPowers.OriginalSectionMembers
import ConditionalPowers.OriginalApproximantProductLaw
import ConditionalPowers.OriginalSourceCoordinateRank
import ConditionalPowers.OriginalStarNormalize
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalFamilyPlanes
open OriginalSourceFamilies OriginalCountablePlanes OriginalPlaneSetPassage OriginalChartStrictness OriginalSourceCoordinateRank OriginalGenericRank
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [HasBesicovitchCovering Y]
variable [MeasurableSpace (Y→L[ℝ]Y)] [BorelSpace (Y→L[ℝ]Y)]
set_option maxHeartbeats 2600000 in
/-- A different full self-similar product at every index is allowed. The rank parameter in the smaller exceptional set is the rank of the one *original* analytic observable, not an approximation hypothesis. Only Section 2 labels used by the graph theorem are taken as input. -/
theorem member {k m:ℕ} (hk:0<k) (basis:Module.Basis (Fin m) ℝ Y)
    (B:Member F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    {d:ℝ} (large:(k:ℝ)<d) (D:SectionData B O G k d):
    Except k ((k*(m-k)-(⌈d⌉₊-k):ℕ):ℝ≥0∞) ((k*(m-k)-(value G O-k):ℕ):ℝ≥0∞)
      (fun K=>Good (B.law O G) (d-k) K):=by
  classical
  let H:=G ∘ B.move
  let U:=B.move ⁻¹' O
  let e:=B.base.e
  let W:=fun i=>pull e (D.U i)
  letI:MeasurableSpace (F→L[ℝ]EuclideanSpace ℝ (Fin k)):=borel _
  letI:BorelSpace (F→L[ℝ]EuclideanSpace ℝ (Fin k)):=⟨rfl⟩
  have hu:IsOpen U:=ou.preimage B.move.continuous
  have hn:U.Nonempty:=ne.preimage' (fun y _=>B.move.surjective y)
  have hne:(e ⁻¹' U).Nonempty:=hn.preimage' (fun y _=>e.surjective y)
  have ha:AnalyticOnNhd ℝ H U:=fun z hz=>(an _ hz).comp (B.forward z)
  have hae:AnalyticOnNhd ℝ (H ∘ e) (e ⁻¹' U):=fun z hz=>(ha _ hz).comp (e.toContinuousLinearMap.analyticAt _)
  have vr:value (H ∘ e) (e ⁻¹' U)=value G O:=(unchanged e.toHomeomorph (fun x=>e.toContinuousLinearMap.analyticAt x) (fun x=>e.symm.toContinuousLinearMap.analyticAt x) ha).trans (unchanged B.move B.forward B.backward an)
  have vH:value H U=value G O:=unchanged B.move B.forward B.backward an
  have ⟨upper,hit,_⟩:=OriginalGenericRank.data (H ∘ e) hne
  have bound: d≤(value G O:ℝ):=by
    obtain ⟨z,hz,tt⟩:=D.test D.whole
    rw [D.zero,add_zero] at tt
    have rg:rk (fderiv ℝ H z) (D.U D.whole)≤value G O:=(restricted _ _).trans (((OriginalGenericRank.data H hn).1 z hz).trans_eq vH)
    exact tt.trans (by exact_mod_cast rg)
  have hkR:k<value G O:=by exact_mod_cast large.trans_le bound
  have hR:value G O≤m:=((OriginalGenericRank.data G ne).2.2).trans_eq (by simpa using Module.finrank_eq_card_basis basis)
  have hdim:k<Module.finrank ℝ F:=by
    obtain ⟨z,_,tt⟩:=D.test D.whole
    rw [D.zero,add_zero] at tt
    have b:rk (fderiv ℝ H z) (D.U D.whole)≤Module.finrank ℝ F:=(LinearMap.finrank_range_le _).trans (Submodule.finrank_le _)
    have bd:(k:ℝ)<(Module.finrank ℝ F:ℝ):=large.trans_le (tt.trans (by exact_mod_cast b))
    exact_mod_cast bd
  obtain ⟨v,hv⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  have av:=D.dims v (by omega)
  have AA:Nonempty (OriginalGraphArity.Data k B.base.raw e (NormalizedWordOperator.frames B.base.L B.base.d B.base.pad) D.U D.h):=Eq.mp (congrArg (fun w=>Nonempty (OriginalGraphArity.Data w B.base.raw e (NormalizedWordOperator.frames B.base.L B.base.d B.base.pad) D.U D.h)) hv.symm) av
  obtain ⟨T⟩:=AA
  have Vw:W D.whole=⊤:=by change pull e (D.U D.whole)=⊤;rw [D.whole_top,pull_top]
  have tt:∀ i,∃ z∈e ⁻¹' U,d≤OriginalAnalyticRankTests.rankOn (H ∘ e) (W i) z+D.h i:=by
    intro i;obtain ⟨z,hz,test⟩:=D.test i
    refine ⟨e.symm z,by change e (e.symm z)∈U;simpa using hz,?_⟩
    change d≤(rk (fderiv ℝ (H ∘ e) (e.symm z)) (pull e (D.U i)):ℝ)+D.h i
    rw [differential e (ha z hz)];exact test
  have low:∀ M i,T.dim M≤rk M (W i)+D.h i:=by
    intro M i;have h:=T.low (M.comp e.symm.toContinuousLinearMap) i
    rw [show rk M (W i)=_ from rank e M (D.U i)];simpa only [right_inv] using h
  have att:∀ M,∃ i,T.dim M=rk M (W i)+D.h i:=by
    intro M;obtain ⟨i,hi⟩:=T.attained (M.comp e.symm.toContinuousLinearMap);exact ⟨i,by rw [show rk M (W i)=_ from rank e M (D.U i)];simpa only [right_inv] using hi⟩
  have attJ:∀ M,∃ i,T.joint M=rk M (W i)+D.h i:=by
    intro M;obtain ⟨i,hi⟩:=T.attainedJ (M.comp e.symm.toContinuousLinearMap);exact ⟨i,by rw [show rk M (W i)=_ from rank e M (D.U i)];simpa only [right_inv] using hi⟩
  let q:=value G O-k
  have qq:q+k=value G O:=Nat.sub_add_cancel hkR.le
  have qbd:q≤k*(m-k):=calc
    q≤m-k:=Nat.sub_le_sub_right hR k
    _≤k*(m-k):=by simpa using Nat.mul_le_mul_right (m-k) hk
  have cU:IsPreconnected (e ⁻¹' U):=e.toHomeomorph.isPreconnected_preimage.mpr (B.move.isPreconnected_preimage.mpr conn)
  obtain ⟨Bad,R,ct,bd,mr,rd,lab⟩:=OriginalProjectedApproximant.source_fromProduct hk B.base.p B.base.L B.base.b B.base.E B.base.meas B.base.recurse B.base.d B.base.similar B.base.lo_pos B.base.d_lo B.base.up_nonneg B.base.d_up B.base.pad B.base.R B.base.R_nonneg B.base.radius e hdim (show 1≤q by dsimp [q];omega) qbd basis (H ∘ e) ((mg.comp B.move.measurable).comp e.continuous.measurable) (e ⁻¹' U) (hu.preimage e.continuous) hae B.base.continuous
    (fun z hz=>(upper z hz).trans_eq (vr.trans qq.symm)) (by obtain ⟨z,hz,h⟩:=hit;exact ⟨z,hz,h.trans (vr.trans qq.symm)⟩)
    W D.whole Vw D.h D.zero D.pos d tt T.dim T.joint T.hsc T.hscJ T.invariant T.invariantJ low att attJ D.r B.base.positive
    (OriginalAddressSpan.rows B.base.E (fun i (_:ℕ)=>B.base.pad i) B.base.span) cU T.grid T.gridJ D.source D.observed
  refine ⟨Bad,R,ct,bd,mr,rd,?_⟩
  intro K rkK outside
  have good:Good (B.raw O G) (d-k) K:=lab K rkK outside
  have same (ν η:Measure Y) [IsFiniteMeasure ν] [IsFiniteMeasure η] (eq:ν=η):Good ν (d-k) K↔Good η (d-k) K:=by cases eq;rfl
  apply (same _ _ (B.law_eq ou mg)).2
  letI:MeasurableSpace K:=borel _
  letI:BorelSpace K:=⟨rfl⟩
  exact @OriginalStarNormalize.good Y K _ _ _ _ (borel K) (B.raw O G) _ B.weight K.orthogonalProjection (by exact K.orthogonalProjection.continuous.measurable) _ (d-k) good.1 good.2
#print axioms member
end ConditionalPowers.OriginalFamilyPlanes
