module
public import CommutingLifts.BicumulantsSquare
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rectangular minor extraction and rank bookkeeping
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Matrix
namespace Square
variable {K I J N : Type*} [Field K] [Fintype I] [Fintype J] [Fintype N]

theorem take_rows (A : Matrix I J K) (h : Fintype.card N ≤ A.rank) :
    ∃ ι : N → I, LinearIndependent K (A.row ∘ ι) := by
  rw [← Matrix.finrank_span_range_row] at h
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose σ hσ using hf
  let e := (Fintype.equivFin N).toEmbedding.trans (Fin.castLEEmb h)
  refine ⟨σ ∘ e,?_⟩
  have he : A.row ∘ (σ ∘ e) = f ∘ e := funext fun i => hσ _
  rw [he]
  exact hi.comp e e.injective

theorem witness (A : Matrix I J K) (h : Fintype.card N ≤ A.rank) :
    ∃ (r : N → I) (c : N → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r,hr⟩ := take_rows A h
  let M := A.submatrix r id
  have hm : M.rank = Fintype.card N :=
    (show LinearIndependent K M.row from hr).rank_matrix
  obtain ⟨c,hc⟩ := take_rows Mᵀ (N := N) (by rw [Matrix.rank_transpose,hm])
  refine ⟨r,c,?_⟩
  exact isUnit_iff_ne_zero.mp ((A.submatrix r c).isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hc)))

omit [Fintype I] in
theorem subadditive (A B : Matrix I J K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← finrank_range_mulVecLin,← finrank_range_mulVecLin,← finrank_range_mulVecLin,
    mulVecLin_add]
  apply (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  omega

theorem complement (A : Matrix I I K) (ha : A * A = A) :
    A.rank + (1 - A).rank = Fintype.card I := by
  have he := subadditive A (1 - A)
  rw [add_sub_cancel,Matrix.rank_one] at he
  exact le_antisymm
    (Matrix.rank_add_rank_le_card_of_mul_eq_zero (by rw [mul_sub,mul_one,ha,sub_self])) he

end Square

end Bicumulants

end
end CommutingLifts
