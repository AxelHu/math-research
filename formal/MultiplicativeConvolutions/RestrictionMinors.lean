import MultiplicativeConvolutions.ActualRowMinors
import Mathlib.LinearAlgebra.Matrix.Rank

/-! All coordinate minors of order l+1 vanish exactly at rank at most l.
Both implications allow rectangular maps, arbitrary coordinate subsets,
and repeated coordinates in the indexing family. -/
noncomputable section
namespace MultiplicativeConvolutions.RestrictionMinors
open Set Matrix Module
open scoped Classical Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem submatrix_rank_le {I' J' : Type*} [Fintype I'] [Fintype J'] (A : Matrix J I ℝ)
    (u : J'→J) (v : I'→I) : (A.submatrix u v).rank≤A.rank := by
  have h₁ := Matrix.rank_submatrix_le u (Equiv.refl I) A
  let D := A.submatrix u (Equiv.refl I)
  have h₂ := Matrix.rank_submatrix_le v (Equiv.refl J') D.transpose
  have hT : (D.transpose.submatrix v (Equiv.refl J'))=(A.submatrix u v).transpose := rfl
  rw [hT,Matrix.rank_transpose,Matrix.rank_transpose] at h₂
  exact h₂.trans h₁

theorem exists_minor (A : Matrix J I ℝ) (l : ℕ) (h : l<A.rank) :
    ∃ u : Fin (l+1)→J,∃ v : Fin (l+1)→I,(A.submatrix u v).det≠0 := by
  obtain ⟨w,hw,_,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range A.row)
  let k := finrank ℝ (Submodule.span ℝ (range A.row))
  have hk : l+1≤k := by simpa only [k,←A.rank_eq_finrank_span_row] using h
  let f (j : Fin (l+1)) : Fin k := ⟨j.val,j.isLt.trans_le hk⟩
  have hf : Function.Injective f := fun i j he=>Fin.ext (congrArg (fun a : Fin k=>a.val) he)
  have hx (j : Fin (l+1)) : w (f j)∈range A.row := hw _
  choose u hu using hx
  let R := A.submatrix u id
  have hi : LinearIndependent ℝ R.row := by
    have he : R.row=w ∘ f := funext (fun j=>hu j)
    rw [he];exact hind.comp _ hf
  obtain ⟨v,hv⟩ := ActualRowMinors.exists_nonzero_minor_of_independent_rows R hi
  exact ⟨u,v,hv⟩

theorem rank_le_iff_minors_zero (A : Matrix J I ℝ) (l : ℕ) :
    A.rank≤l ↔ ∀ u : Fin (l+1)→J,∀ v : Fin (l+1)→I,(A.submatrix u v).det=0 := by
  constructor
  · intro h u v
    by_contra hn
    have hr := (A.submatrix u v).rank_of_isUnit ((A.submatrix u v).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
    have hsub := (submatrix_rank_le A u v).trans h
    rw [hr,Fintype.card_fin] at hsub
    omega
  · intro h
    by_contra! hn
    obtain ⟨u,v,hv⟩ := exists_minor A l hn
    exact hv (h u v)

end MultiplicativeConvolutions.RestrictionMinors
