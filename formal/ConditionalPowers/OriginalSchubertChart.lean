import ConditionalPowers.OriginalOperatorRankDimension
import ConditionalPowers.OriginalQuotientRank
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped ENNReal
namespace ConditionalPowers.OriginalSchubertChart
variable {P X Z Y:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- Sharp upper Hausdorff bound on the literal Grassmann coordinate chart,
for every fixed source subspace (represented by X). H and T are the
restrictions of the horizontal and vertical coordinate projections to X.
They may each have a kernel. No transversality of X to either coordinate
block, nor regularity of the rank stratum, is assumed. -/
theorem bound (H:X→L[ℝ]Y) (T:X→L[ℝ]Z) (coord:∀ x,H x=0 → T x=0 → x=0)
    (C:P→L[ℝ](Z→L[ℝ]Y)) (sur:Surjective C) (u:ℕ) (hy:u≤Module.finrank ℝ Y) (hx:u≤Module.finrank ℝ X):
    dimH {a:P | Module.finrank ℝ (H+(C a).comp T).range≤u} ≤
      ((Module.finrank ℝ P-(Module.finrank ℝ Y-u)*(Module.finrank ℝ X-u):ℕ):ℝ≥0∞):=by
  classical
  let J:=T.toLinearMap
  let U:=J.ker.map H.toLinearMap
  let d:=Module.finrank ℝ (Y⧸U)
  let V:=Fin d→ℝ
  let e:(Y⧸U)≃ₗ[ℝ]V:=(Module.finBasis ℝ (Y⧸U)).equivFun
  let Q:Y→ₗ[ℝ]V:=e.toLinearMap.comp U.mkQ
  have qs:Surjective Q:=e.surjective.comp U.mkQ_surjective
  have hk:Q.ker=U:=by ext y;change e (U.mkQ y)=0 ↔ _;rw [map_eq_zero_iff e e.injective];change y∈U.mkQ.ker ↔ y∈U; rw [U.ker_mkQ]
  let h₀:=H.toLinearMap.domRestrict J.ker
  have inj:Injective h₀:=by
    apply LinearMap.ker_eq_bot.mp;apply eq_bot_iff.mpr;intro x h
    exact Subtype.ext (coord x.val h x.property)
  have dimU:Module.finrank ℝ U=Module.finrank ℝ J.ker:=by
    change Module.finrank ℝ (J.ker.map H.toLinearMap)=_
    rw [←LinearMap.range_domRestrict];exact LinearMap.finrank_range_of_inj inj
  have dv:Module.finrank ℝ V+Module.finrank ℝ U=Module.finrank ℝ Y:=by
    rw [←e.finrank_eq];exact U.finrank_quotient_add_finrank
  have dx:=J.finrank_range_add_finrank_ker
  obtain ⟨I,hi⟩:=J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  let Q':=Q.toContinuousLinearMap
  let I':=I.toContinuousLinearMap
  let S:=J.range
  let A₀: S→L[ℝ]V := (Q'.comp H).comp I'
  let D:P→L[ℝ](S→L[ℝ]V):=((ContinuousLinearMap.compL ℝ S Y V) Q').comp
    (((ContinuousLinearMap.compL ℝ S Z Y).flip S.subtypeL).comp C)
  obtain ⟨O,ho⟩:=Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr qs)
  obtain ⟨N,hn⟩:=S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have ds:Surjective D:=by
    intro W;obtain ⟨a,ha⟩:=sur ((O.comp (W.toLinearMap.comp N)).toContinuousLinearMap)
    refine ⟨a,?_⟩;apply ContinuousLinearMap.ext;intro z;change Q (C a z.val)=W z
    rw [ha];change Q (O (W (N (S.subtype z))))=W z
    have hN:N (S.subtype z)=z:=LinearMap.congr_fun hn z
    rw [hN];exact LinearMap.congr_fun ho (W z)
  have ri (z:S):T (I z)=z.val:=congrArg Subtype.val (LinearMap.congr_fun hi z)
  have rank (a:P):Module.finrank ℝ (H+(C a).comp T).range=Module.finrank ℝ (A₀+D a).range+Module.finrank ℝ U:=by
    have base:=OriginalQuotientRank.reduce H.toLinearMap J Q hk I hi (C a).toLinearMap
    have eq:(Q.comp (H.toLinearMap+(C a).toLinearMap.comp J)).comp I=(A₀+D a).toLinearMap:=by
      apply LinearMap.ext;intro z;change Q (H (I z)+C a (T (I z)))=Q (H (I z))+Q (C a z.val)
      rw [map_add,ri]
    dsimp only at base;rw [eq,hk] at base;exact base
  by_cases small:u<Module.finrank ℝ U
  · have empty:{a:P|Module.finrank ℝ (H+(C a).comp T).range≤u}=∅:=by
      apply eq_empty_iff_forall_notMem.mpr;intro a ha;change _≤u at ha;rw [rank] at ha;omega
    rw [empty,dimH_empty];exact zero_le _
  · have ru:Module.finrank ℝ U≤u:=by omega
    have hv':u-Module.finrank ℝ U≤Module.finrank ℝ V:=by omega
    have hs':u-Module.finrank ℝ U≤Module.finrank ℝ S:=by change _≤Module.finrank ℝ J.range;omega
    have result:=OriginalOperatorRankDimension.bound D ds A₀ (u-Module.finrank ℝ U) hv' hs'
    have yEq:Module.finrank ℝ V-(u-Module.finrank ℝ U)=Module.finrank ℝ Y-u:=by omega
    have xEq:Module.finrank ℝ S-(u-Module.finrank ℝ U)=Module.finrank ℝ X-u:=by change Module.finrank ℝ J.range-_= _;omega
    rw [yEq,xEq] at result
    apply le_trans (dimH_mono ?_) result
    intro a ha; change _≤u at ha
    rw [rank] at ha;change Module.finrank ℝ (A₀+D a).range≤u-Module.finrank ℝ U;omega
#print axioms bound
end ConditionalPowers.OriginalSchubertChart
