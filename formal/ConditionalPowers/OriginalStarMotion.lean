import ConditionalPowers.OriginalGrassmannOperator
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalStarMotion
variable {X U:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
abbrev V (s:ℕ):=EuclideanSpace ℝ (Fin s)
local instance compX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance compK {s:ℕ} (P:X→L[ℝ]V s):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- Motion means a genuine pin increment changes just its own row,
nontrivially on the kernel of the unframed observed map. -/
def isolated {s:ℕ} (P:X→L[ℝ]V s) (D:U→L[ℝ](X→L[ℝ]V s)):Prop:=
  ∀ i:Fin s,∃ z:U,∃ w:X,P w=0 ∧ ∃ t:ℝ,t≠0 ∧ D z w=t • EuclideanSpace.basisFun (Fin s) ℝ i
/-- Isolated row motion survives every invertible stopped source frame.
No uniform lower bound, nor an assumption on the rescaled pin measures,
is built into this assertion. -/
theorem nonzero {s:ℕ} (P:X→L[ℝ]V s) (hp:Surjective P) (D:U→L[ℝ](X→L[ℝ]V s))
    (hd:isolated P D) (C:X≃L[ℝ]X) (θ:V s) (hθ:θ≠0):
    OriginalGrassmannOperator.op D (P.comp C.toContinuousLinearMap) C.toContinuousLinearMap θ≠0:=by
  classical
  obtain ⟨i,hi⟩:∃ i,θ i≠0:=by
    by_contra! hh
    exact hθ (by ext i;simpa using hh i)
  obtain ⟨z,w,hw,t,ht,hD⟩:=hd i
  let Q:=P.comp C.toContinuousLinearMap
  have hQ:Surjective Q:=hp.comp C.surjective
  let w':Q.ker:=⟨C.symm w,by change P (C (C.symm w))=0;simpa only [C.apply_symm_apply] using hw⟩
  let v:=((D z).comp C.toContinuousLinearMap).adjoint θ
  intro zero
  have hh:Q.ker.orthogonalProjection v=0:=by
    apply Subtype.ext;change Q.ker.subtypeL (Q.ker.orthogonalProjection v)=0
    rw [←OriginalGrassmannOperator.actual D Q hQ C.toContinuousLinearMap θ z,zero];rfl
  have e:⟪v,(w':X)⟫=0:=by
    rw [←Submodule.inner_orthogonalProjection_eq_of_mem_right w' v,hh,inner_zero_left]
  have neq:⟪v,(w':X)⟫=t*θ i:=by
    dsimp only [v];rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪θ,D z (C (C.symm w))⟫=_
    rw [C.apply_symm_apply,hD,real_inner_smul_right,EuclideanSpace.inner_basisFun_real]
  exact (mul_ne_zero ht hi) (neq.symm.trans e)
/-- Compactness makes this a single positive test, uniform in frame,
base point and the entire compact nonzero frequency annulus. -/
theorem uniform {Z:Type*} [TopologicalSpace Z] {s:ℕ} (K:Set Z) (hc:IsCompact K)
    (P:Z→X→L[ℝ]V s) (D:Z→U→L[ℝ](X→L[ℝ]V s)) (C:Z→X≃L[ℝ]X) (θ:Z→V s)
    (hP:ContinuousOn P K) (hD:ContinuousOn D K) (hC:ContinuousOn (fun z=>(C z).toContinuousLinearMap) K)
    (hθ:ContinuousOn θ K) (sur:∀ z∈K,Surjective (P z)) (hm:∀ z∈K,isolated (P z) (D z))
    (hn:∀ z∈K,θ z≠0):
    ∃ β:ℝ,0<β ∧ ∀ z∈K,β≤‖OriginalGrassmannOperator.op (D z) ((P z).comp (C z).toContinuousLinearMap) (C z).toContinuousLinearMap (θ z)‖:=by
  let Q:=fun z=>(P z).comp (C z).toContinuousLinearMap
  let F:=fun z=>OriginalGrassmannOperator.op (D z) (Q z) (C z).toContinuousLinearMap (θ z)
  have hQ:ContinuousOn Q K:=hP.clm_comp hC
  have hf:ContinuousOn F K:=by
    have h₁:ContinuousOn (fun z=>(C z).toContinuousLinearMap.adjoint) K:=ContinuousLinearMap.adjoint.continuous.comp_continuousOn hC
    have he:Continuous (fun t:V s=>OriginalGrassmannOperator.eval (Y:=X) t):=(ContinuousLinearMap.apply ℝ X).continuous.clm_comp continuous_const
    have hproj:ContinuousOn (fun z=>OriginalMovingProjection.formula (Q z)) K:=fun z hz=>(OriginalMovingProjection.continuousAt_formula (Q z) ((sur z hz).comp (C z).surjective)).comp_continuousWithinAt (hQ z hz)
    exact hproj.clm_comp (h₁.clm_comp ((he.comp_continuousOn hθ).clm_comp hD))
  by_cases hne:K.Nonempty
  · obtain ⟨z,hz,hmin⟩:=hc.exists_isMinOn hne hf.norm
    exact ⟨‖F z‖,norm_pos_iff.mpr (nonzero _ (sur _ hz) _ (hm _ hz) _ _ (hn _ hz)),fun _ hw=>hmin hw⟩
  · exact ⟨1,zero_lt_one,fun z hz=>False.elim (hne ⟨z,hz⟩)⟩
#print axioms nonzero
#print axioms uniform
end ConditionalPowers.OriginalStarMotion
