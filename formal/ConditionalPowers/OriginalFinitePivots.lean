import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalFinitePivots
variable {ι Z Y:Type*} [Fintype ι] [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Y] [Module ℝ Y]
attribute [local instance] Classical.propDecidable
def head (b:Module.Basis ι ℝ Z) (J:Set ι):Z→ₗ[ℝ](J→ℝ):=LinearMap.pi fun i=>b.coord i.val
def put (b:Module.Basis ι ℝ Z) (J:Set ι):(J→ℝ)→ₗ[ℝ]Z:=(Pi.basisFun ℝ J).constr ℝ (fun i:J=>b i.val)
theorem hit (b:Module.Basis ι ℝ Z) (J:Set ι) (i:J):head b J (b i.val)=Pi.basisFun ℝ J i:=by
  classical
  funext j;change b.repr (b i.val) j.val=_
  rw [b.repr_self_apply,Pi.basisFun_apply,Pi.single_apply]; simp only [Subtype.ext_iff,eq_comm]
omit [Fintype ι] in
theorem miss (b:Module.Basis ι ℝ Z) (J:Set ι) (i:ι) (hi:i∉J):head b J (b i)=0:=by
  funext j;change b.repr (b i) j.val=0
  rw [b.repr_self_apply];exact if_neg (fun h:i=j.val=>hi (h.symm ▸ j.property))
theorem right (b:Module.Basis ι ℝ Z) (J:Set ι):(head b J).comp (put b J)=LinearMap.id:=by
  apply (Pi.basisFun ℝ J).ext;intro i
  change head b J (put b J (Pi.basisFun ℝ J i))=_
  rw [put,Module.Basis.constr_basis,hit];rfl
theorem cross (b:Module.Basis ι ℝ Z) (J:Set ι):(head b Jᶜ).comp (put b J)=0:=by
  apply (Pi.basisFun ℝ J).ext;intro i
  change head b Jᶜ (put b J (Pi.basisFun ℝ J i))=0
  rw [put,Module.Basis.constr_basis];exact miss b Jᶜ i.val (fun h=>h i.property)
theorem reconstruct (b:Module.Basis ι ℝ Z) (J:Set ι):
    (put b J).comp (head b J)+(put b Jᶜ).comp (head b Jᶜ)=LinearMap.id:=by
  apply b.ext;intro i
  change put b J (head b J (b i))+put b Jᶜ (head b Jᶜ (b i))=b i
  by_cases h:i∈J
  · rw [hit b J ⟨i,h⟩,miss b Jᶜ i (fun hh=>hh h),map_zero,add_zero,put,Module.Basis.constr_basis]
  · rw [miss b J i h,hit b Jᶜ ⟨i,h⟩,map_zero,zero_add,put,Module.Basis.constr_basis]
/-- Every onto observation in an arbitrary fixed ambient basis comes from
one of finitely many ordinary coordinate charts, as a matrix parameter
and an invertible output change. The head/tail readouts are fixed by
the pivot set; only that set is chosen from the observation. -/
theorem cover (b:Module.Basis ι ℝ Z) (Q:Z→ₗ[ℝ]Y) (sur:Surjective Q):
    ∃ (J:Set ι),Fintype.card J=Module.finrank ℝ Y ∧ ∃ (L:(J→ℝ)≃ₗ[ℝ]Y) (a:((Jᶜ:Set ι)→ℝ)→ₗ[ℝ](J→ℝ)),
      Q=L.toLinearMap.comp (head b J+a.comp (head b Jᶜ)):=by
  classical
  let v:=fun i=>Q (b i)
  obtain ⟨J,_,_,sp,li⟩:=exists_linearIndepOn_extension (linearIndepOn_empty ℝ v) (empty_subset (univ:Set ι))
  let rows:=fun i:J=>v i.val
  have span:⊤≤Submodule.span ℝ (range rows):=by
    rw [image_univ,image_eq_range v J] at sp
    have cover:range v=Q '' range b:=by rw [←Set.range_comp];rfl
    have big:Submodule.span ℝ (range v)=⊤:=by rw [cover,←Submodule.map_span,b.span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr sur]
    rw [←big];exact Submodule.span_le.mpr sp
  let B:Module.Basis J ℝ Y:=Module.Basis.mk li span
  let L: (J→ℝ)≃ₗ[ℝ]Y:=B.equivFun.symm
  have piv (i:J):L (Pi.basisFun ℝ J i)=Q (b i.val):=by
    have hb:B i=Q (b i.val):=Module.Basis.mk_apply _ _ i
    rw [←hb];apply B.equivFun.injective
    change B.equivFun (B.equivFun.symm _)=B.equivFun (B i)
    rw [LinearEquiv.apply_symm_apply];funext j
    simp [Pi.basisFun_apply,Pi.single_apply,B.equivFun_self,eq_comm]
  have left:Q.comp (put b J)=L.toLinearMap:=by
    apply (Pi.basisFun ℝ J).ext;intro i
    change Q (put b J (Pi.basisFun ℝ J i))=_
    rw [put,Module.Basis.constr_basis];exact (piv i).symm
  let a:=L.symm.toLinearMap.comp (Q.comp (put b Jᶜ))
  refine ⟨J,(Module.finrank_eq_card_basis B).symm,L,a,?_⟩
  apply LinearMap.ext;intro z
  have d:=LinearMap.congr_fun (reconstruct b J) z
  change put b J (head b J z)+put b Jᶜ (head b Jᶜ z)=z at d
  change Q z=L (head b J z+L.symm (Q (put b Jᶜ (head b Jᶜ z))))
  rw [map_add,LinearEquiv.apply_symm_apply]
  have hL:Q (put b J (head b J z))=L (head b J z):=LinearMap.congr_fun left _
  rw [←hL]
  exact (congrArg Q d).symm.trans (by rw [map_add])
#print axioms right
#print axioms reconstruct
#print axioms cover
end ConditionalPowers.OriginalFinitePivots
