import MultiplicativeConvolutions.SubspaceCoordinatePivot
import MultiplicativeConvolutions.OriginalDistance

/-! For a full-spark matrix, evaluate the quadratic derivative on a coordinate pivot of an arbitrary subspace. Turning on exactly the pivot coordinates isolates its nonzero minor, the coordinate-mask version of the paper's Cauchy--Binet argument. -/
noncomputable section
namespace MultiplicativeConvolutions.FullSparkQuadratic
open Set Matrix Module MeasureTheory
open MultiplicativeConvolutions.SubspaceCoordinatePivot MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.AnalyticActualDifferential MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.ScalarEntropyDimension
open scoped Classical Matrix
variable {I : Type*} [Fintype I] {q : ℕ}
def quadratic (A : Matrix (Fin q) I ℝ) (c x : I→ℝ) (j : Fin q):=∑ i,A j i*(x i-c i)^2
theorem analytic_quadratic (A : Matrix (Fin q) I ℝ) (c : I→ℝ) : AnalyticOnNhd ℝ (quadratic A c) univ:=by
  intro x _
  apply analyticAt_pi_iff.mpr
  intro j
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul ((((ContinuousLinearMap.proj i : (I→ℝ)→L[ℝ]ℝ).analyticAt _).sub analyticAt_const).pow 2)
theorem quadratic_derivative (A : Matrix (Fin q) I ℝ) (c x v : I→ℝ) (j : Fin q) :
    fderiv ℝ (quadratic A c) x v j=∑ i,A j i*(2*(x i-c i)*v i):=by
  let P (i : I):=(ContinuousLinearMap.proj i : (I→ℝ)→L[ℝ]ℝ)
  let D (j : Fin q):=∑ i,A j i • ((2 • (x i-c i)^(2-1)) • P i)
  have h : HasFDerivAt (quadratic A c) (ContinuousLinearMap.pi D) x:=by
    apply hasFDerivAt_pi.mpr
    intro k
    exact HasFDerivAt.fun_sum (fun i (_ : i∈Finset.univ)=>((((P i).hasFDerivAt).sub_const (c i)).pow 2).const_mul (A k i))
  rw [h.fderiv]
  change (∑ i,A j i • ((2 • (x i-c i)^(2-1)) • P i)) v=_
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [P,two_mul,smul_eq_mul]

def FullSpark (A : Matrix (Fin q) I ℝ) : Prop:=
  ∀ T : Finset I,T.card=q → LinearIndependent ℝ (fun i : T=>A.col i)
theorem smaller_columns (A : Matrix (Fin q) I ℝ) (h : FullSpark A) (hq : q≤Fintype.card I)
    {d : ℕ} (e : Fin d ↪ I) (hd : d≤q) : LinearIndependent ℝ (fun j=>A.col (e j)):=by
  let S:=Finset.univ.map e
  have hc : S.card=d:=by simp [S]
  obtain ⟨T,hT,_,hcard⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ S) (hc.le.trans hd) (by simpa using hq)
  let g (j : Fin d) : T:=⟨e j,hT (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
  exact (h T hcard).comp g (fun i j he=>e.injective (congrArg Subtype.val he))
theorem rank_on_subspace (A : Matrix (Fin q) I ℝ) (c : I→ℝ) (h : FullSpark A) (hq : q≤Fintype.card I)
    (U : Submodule ℝ (EuclideanSpace ℝ I)) :
    ∃ x∈univ,finrank ℝ (LinearMap.range ((actual (quadratic A c) x).toLinearMap.domRestrict U))=min q (finrank ℝ U):=by
  let d:=min q (finrank ℝ U)
  obtain ⟨e,hs⟩:=coordinate_pivot U d (min_le_right ..)
  let x (i : I):=c i+if i∈Set.range e then 1/2 else 0
  let T:=(actual (quadratic A c) x).toLinearMap.domRestrict U
  have hi:=smaller_columns A h hq e (min_le_left ..)
  have hR (j : Fin d) : coords.symm (A.col (e j))∈LinearMap.range T:=by
    obtain ⟨w,hw⟩:=hs (Pi.single j (1:ℝ))
    refine ⟨w,?_⟩
    change coords.symm (fderiv ℝ (quadratic A c) x (coords w.val))=_
    apply congrArg coords.symm
    funext k
    rw [quadratic_derivative,Finset.sum_eq_single_of_mem (e j) (Finset.mem_univ _)]
    · have hj:=congrFun hw j
      simp only [Pi.single_eq_same] at hj
      change coords w.val (e j)=1 at hj
      simp [x,hj,Matrix.col]
    · intro i _ hij
      by_cases hr : i∈Set.range e
      · obtain ⟨l,rfl⟩:=hr
        have hlj : l≠j:=fun he=>hij (congrArg e he)
        have hh:=congrFun hw l
        change coords w.val (e l)=((Pi.single j (1:ℝ)) : Fin d→ℝ) l at hh
        rw [Pi.single_eq_of_ne hlj] at hh
        simp [hh]
      · have hxi : x i=c i:=by unfold x;rw [if_neg hr,add_zero]
        rw [hxi];ring
  let Y (j : Fin d) : LinearMap.range T:=⟨_,hR j⟩
  have hY : LinearIndependent ℝ Y:=by
    apply LinearIndependent.of_comp (LinearMap.range T).subtype
    exact hi.map' coords.symm.toLinearMap (LinearMap.ker_eq_bot.mpr coords.symm.injective)
  have hlow : d≤finrank ℝ (LinearMap.range T):=by simpa using hY.fintype_card_le_finrank
  refine ⟨x,mem_univ _,le_antisymm (le_min ?_ (LinearMap.finrank_range_le _)) hlow⟩
  simpa only [finrank_euclideanSpace,Fintype.card_fin] using (LinearMap.range T).finrank_le
end MultiplicativeConvolutions.FullSparkQuadratic
