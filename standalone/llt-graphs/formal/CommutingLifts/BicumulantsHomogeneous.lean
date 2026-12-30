module
public import CommutingLifts.BicumulantsProjector

/-!
# Complementary bidegrees and restriction of the columns of a minor
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix
namespace Packed
open Convolution
variable {B G K I J : Type*} [Fintype B] [Field K]
  (D : Packed B G) (c : Perm B → K)

def bidegree := ∑ i, D.pos i

theorem dual (u v : Word B G) (h : u.wt + v.wt ≠ D.bidegree) :
    D.blank.top u v = 0 := by
  rw [Board.top]
  split
  · refine sum_eq_zero fun σ _ => ?_
    split
    · rename_i ht
      apply False.elim
      apply h
      rw [← Word.wt_plus,Word.wt,← Equiv.sum_comp σ,bidegree]
      exact sum_congr rfl fun i _ => (ht i).2
    · rfl
  · rfl

theorem supported (u v : Word B G) (h : u.wt + v.wt ≠ D.bidegree) :
    D.entry c u v = 0 := by
  apply sum_eq_zero
  intro g _
  rw [D.dual u (v.act g) (by rwa [Word.wt_act]),Int.cast_zero,mul_zero]

variable [Fintype I] [Fintype J] (u v : I → Word B G)

theorem in_row (hf : (D.gram c u v).det ≠ 0) (i : I) :
    ∃ j, (u i).wt + (v j).wt = D.bidegree := by
  by_contra! hn
  exact hf (Matrix.det_eq_zero_of_row_eq_zero i fun j => D.supported c (u i) (v j) (hn j))

theorem in_column (hf : (D.gram c u v).det ≠ 0) (j : I) :
    ∃ i, (u i).wt + (v j).wt = D.bidegree := by
  by_contra! hn
  exact hf (Matrix.det_eq_zero_of_column_eq_zero j fun i => D.supported c (u i) (v j) (hn i))

theorem restrict_minor (hf : (D.gram c u v).det ≠ 0)
    (f : J → I) (hi : Function.Injective f) :
    ∃ (r : J → I) (t : J → J), (D.gram c (u ∘ r) (v ∘ f ∘ t)).det ≠ 0 := by
  let M := D.gram c u (v ∘ f)
  have he : LinearIndependent K Mᵀ.row :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hf).comp f hi
  have hr : M.rank = Fintype.card J := (Matrix.rank_transpose M).symm.trans he.rank_matrix
  obtain ⟨r,t,h⟩ := Square.witness M hr.ge
  exact ⟨r,t,same_det h⟩

theorem juxtapose (hf : (D.gram c u v).det ≠ 0)
    (x y : J → Word B G) (hx : (D.gram c x y).det ≠ 0)
    (hd : ∀ i j, (v i).wt ≠ (y j).wt) :
    (D.gram c (Sum.elim u x) (Sum.elim v y)).det ≠ 0 := by
  have h0 (i : I) (j : J) : D.entry c (u i) (y j) = 0 := by
    obtain ⟨k,hk⟩ := D.in_row c u v hf i
    exact D.supported _ _ _ (fun he => hd k j (add_left_cancel (hk.trans he.symm)))
  have he : D.gram c (Sum.elim u x) (Sum.elim v y) =
      Matrix.fromBlocks (D.gram c u v) 0 (D.gram c x v) (D.gram c x y) := by
    ext (i|i) (j|j)
    · rfl
    · exact h0 i j
    · rfl
    · rfl
  rw [he]
  apply same_det
  exact (Matrix.det_fromBlocks_zero₁₂ _ _ _).trans_ne (mul_ne_zero hf hx)

end Packed

end Bicumulants

end
end CommutingLifts
