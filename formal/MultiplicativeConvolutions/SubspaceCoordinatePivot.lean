import MultiplicativeConvolutions.RestrictionMinors
import MultiplicativeConvolutions.EuclideanKernelProjection

/-! Every subspace of dimension at least d has d coordinates whose restriction to it is surjective, with the actual coordinate subset selected as a nonzero minor of a basis frame. -/
noncomputable section
namespace MultiplicativeConvolutions.SubspaceCoordinatePivot
open Set Matrix Module
open MultiplicativeConvolutions.EuclideanKernelProjection MultiplicativeConvolutions.ActualRowMinors
open scoped Matrix Classical
variable {I : Type*} [Fintype I]
theorem coordinate_pivot (U : Submodule ℝ (EuclideanSpace ℝ I)) (d : ℕ) (hd : d≤finrank ℝ U) :
    ∃ e : Fin d ↪ I,Function.Surjective (fun v : U=>fun j : Fin d=>coords v.val (e j)) := by
  cases d with
  | zero=>
    refine ⟨⟨Fin.elim0,fun i=>Fin.elim0 i⟩,fun y=>⟨0,funext (fun j=>Fin.elim0 j)⟩⟩
  | succ n=>
    let B:=Module.finBasis ℝ U
    let f : Fin (n+1) ↪ Fin (finrank ℝ U):=Fin.castLEEmb hd
    let T:=coords.toLinearMap.comp U.subtype
    let W : Matrix (Fin (n+1)) I ℝ:=fun j=>T (B (f j))
    have hin : Function.Injective T:=coords.injective.comp Subtype.val_injective
    have hW : LinearIndependent ℝ W.row:=(B.linearIndependent.comp f f.injective).map' T (LinearMap.ker_eq_bot.mpr hin)
    obtain ⟨g,hg⟩:=exists_nonzero_minor_of_independent_rows W hW
    let P:=W.submatrix id g
    have hi : Function.Injective g:=by
      intro i j hij
      by_contra hn
      apply hg
      exact Matrix.det_zero_of_column_eq hn (fun k=>by simp [Matrix.submatrix,hij])
    have hs : Function.Surjective P.transpose.mulVec:=Matrix.mulVec_surjective_iff_isUnit.mpr
      (P.transpose.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_transpose] using hg)))
    refine ⟨⟨g,hi⟩,fun y=>?_⟩
    obtain ⟨z,hz⟩:=hs y
    refine ⟨∑ j,z j • B (f j),?_⟩
    funext k
    have hlin:=congrArg (fun a : I→ℝ=>a (g k)) (show T (∑ j,z j • B (f j))=∑ j,z j • T (B (f j)) by simp)
    calc
      _ = (∑ j,z j • T (B (f j))) (g k):=hlin
      _ = (P.transpose.mulVec z) k:=by simp [Matrix.mulVec,dotProduct,P,W,Matrix.submatrix,Pi.smul_apply,smul_eq_mul,mul_comm]
      _ = y k:=congrFun hz k
end MultiplicativeConvolutions.SubspaceCoordinatePivot
