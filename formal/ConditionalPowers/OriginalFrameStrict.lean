import ConditionalPowers.OriginalAttainedStrictness
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalFrameStrict
open PhysicalJointRows OriginalAttainedStrictness
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ F] in
theorem onto {k:ℕ} (P:F→L[ℝ](Fin k→ℝ)) (hs:Surjective P) (L:F→L[ℝ]ℝ) (w:F) (hw:P w=0) (nz:L w≠0):
    Surjective (join P L):=by
  intro y; obtain ⟨x,hx⟩:=hs (fun j=>y (some j))
  let c:=(y none-L x)/(L w)
  refine ⟨x+c • w,?_⟩;funext i;cases i with
  | none=>change L (x+c • w)=y none;rw [map_add,map_smul,smul_eq_mul];dsimp [c];field_simp;ring
  | some i=>change P (x+c • w) i=y (some i);rw [map_add,map_smul,hw,smul_zero,add_zero,hx]
/-- Proper rank-plus-cost tests imply the required strict gain for every
independent adjoined functional, not just a chosen orthogonal row. -/
theorem gain {ι:Type*} {k:ℕ} (P:F→L[ℝ](Fin k→ℝ)) (hs:Surjective P) (S:ι→Submodule ℝ F) (whole:ι)
    (all:S whole=⊤) (h:ι→ℝ) (hw:h whole=0)
    (prop:∀ i,i≠whole → (k:ℝ)<testRank P.toLinearMap (S i)+h i)
    (J:(F→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (att:∀ L:F→L[ℝ]ℝ,∃ i,J (join P L)=testRank (join P L).toLinearMap (S i)+h i)
    (L:F→L[ℝ]ℝ) (w:F) (pw:P w=0) (lw:L w≠0):
    (k:ℝ)<J (join P L):=by
  obtain ⟨i,eq⟩:=att L;rw [eq];by_cases hi:i=whole
  · rw [hi,all,hw,add_zero,top _ (onto P hs L w pw lw)]
    simp
  · have r:=monotone_joint P L (S i)
    exact (prop i hi).trans_le (add_le_add (Nat.cast_le.mpr r) le_rfl)
omit [FiniteDimensional ℝ F] in
/-- Pull the adjoined inner-product row back through the actual invertible
stopping frame. Invariance on the true joint law and gain at the base
give the entire framed strict family, without an openness assumption. -/
theorem framed {k:ℕ} (P:F→L[ℝ](Fin k→ℝ)) (C:F≃L[ℝ]F)
    (J:(F→L[ℝ](Option (Fin k)→ℝ))→ℝ) (inv:∀ B,J (B.comp C.toContinuousLinearMap)=J B)
    (gain':∀ L:F→L[ℝ]ℝ,∀ w:F,P w=0 → L w≠0 → (k:ℝ)<J (join P L))
    (v:F) (unit:‖v‖=1) (zero:(P.comp C.toContinuousLinearMap) v=0):
    (k:ℝ)<J (join (P.comp C.toContinuousLinearMap) (innerSL ℝ v)):=by
  let L:=(innerSL ℝ v).comp C.symm.toContinuousLinearMap
  have nz:L (C v)≠0:=by
    change ⟪v,C.symm (C v)⟫≠0;rw [C.symm_apply_apply,real_inner_self_eq_norm_sq,unit];norm_num
  have eq:join (P.comp C.toContinuousLinearMap) (innerSL ℝ v)=(join P L).comp C.toContinuousLinearMap:=by
    apply ContinuousLinearMap.ext;intro x;funext i;cases i with
    | none=>change ⟪v,x⟫=⟪v,C.symm (C x)⟫;rw [C.symm_apply_apply]
    | some i=>rfl
  rw [eq,inv];exact gain' L (C v) zero nz
#print axioms gain
#print axioms framed
end ConditionalPowers.OriginalFrameStrict
