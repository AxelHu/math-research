import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Analytic.Constructions

/-! The actual minors of the augmented differential are linear in the
test direction. A single point of full rank on the direction's
perpendicular gives a nonzero augmented square minor. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualRowMinors
open Set Finset Matrix
open scoped Matrix

variable {I : Type*} {r : ℕ}

def augmented (A : Matrix (Fin r) I ℝ) (v : I→ℝ) : Matrix (Fin (r+1)) I ℝ :=
  Fin.cons v A

def minor (A : Matrix (Fin r) I ℝ) (e : Fin (r+1)→I) (v : I→ℝ) : ℝ :=
  ((augmented A v).submatrix id e).det

section Rank
variable [Fintype I]

theorem augmented_mulVec (A : Matrix (Fin r) I ℝ) (v x : I→ℝ) :
    augmented A v *ᵥ x=Fin.cons (v ⬝ᵥ x) (A *ᵥ x) := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i <;> rfl

theorem independent_augmented_of_restricted_surjective (A : Matrix (Fin r) I ℝ) {v : I→ℝ}
    (hv : v≠0) (hs : ∀ y : Fin r→ℝ,∃ x, v ⬝ᵥ x=0 ∧ A *ᵥ x=y) :
    LinearIndependent ℝ (augmented A v).row := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have hgA : g ᵥ* augmented A v=0 := by rwa [vecMul_eq_sum]
  have hAll (y : Fin r→ℝ) : (fun i : Fin r=>g i.succ) ⬝ᵥ y=0 := by
    obtain ⟨x,hx,hy⟩ := hs y
    have H : g ⬝ᵥ (augmented A v *ᵥ x)=0 := by rw [dotProduct_mulVec,hgA,zero_dotProduct]
    rw [augmented_mulVec,hx,hy] at H
    change g ⬝ᵥ Matrix.vecCons 0 y=0 at H
    simpa [Matrix.dotProduct_cons,Matrix.vecHead,Matrix.vecTail] using H
  have hS (i : Fin r) : g i.succ=0 := by
    simpa only [dotProduct_single,mul_one] using hAll (Pi.single i (1:ℝ))
  have h0 : g 0=0 := by
    have H : g 0 • v=0 := by
      change g ᵥ* Matrix.of (Matrix.vecCons v A)=0 at hgA
      rw [Matrix.vecMul_cons,Matrix.vecMul_eq_sum] at hgA
      simpa only [Matrix.vecHead,Matrix.vecTail,Function.comp_apply,hS,zero_smul,Finset.sum_const_zero,add_zero] using hgA
    exact (smul_eq_zero.mp H).resolve_right hv
  exact fun i=>Fin.cases h0 hS i

theorem exists_nonzero_minor_of_independent_rows (W : Matrix (Fin (r+1)) I ℝ)
    (hW : LinearIndependent ℝ W.row) :
    ∃ e : Fin (r+1)→I,(W.submatrix id e).det≠0 := by
  classical
  have hDim : Module.finrank ℝ (Submodule.span ℝ (Set.range W.col))=r+1 := by
    rw [←Matrix.rank_eq_finrank_span_cols,hW.rank_matrix,Fintype.card_fin]
  obtain ⟨w₀,hw₀,_,hind₀⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range W.col)
  let e₀ := finCongr hDim.symm
  let w := w₀ ∘ e₀
  have hw (i : Fin (r+1)) : w i∈Set.range W.col := hw₀ (e₀ i)
  have hind : LinearIndependent ℝ w := hind₀.comp _ e₀.injective
  choose e he using hw
  refine ⟨e,?_⟩
  intro hD
  obtain ⟨g,hg,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hD
  apply hg
  have hCols (j : Fin (r+1)) : (W.submatrix id e).col j=w j := he j
  simp only [Matrix.mulVec_eq_sum,op_smul_eq_smul] at hm
  change (∑ j,g j • (W.submatrix id e).col j)=0 at hm
  simp_rw [hCols] at hm
  exact funext (fun i=>(Fintype.linearIndependent_iff.mp hind) g hm i)

theorem nonzero_augmented_minor (A : Matrix (Fin r) I ℝ) {v : I→ℝ}
    (hv : v≠0) (hs : ∀ y : Fin r→ℝ,∃ x, v ⬝ᵥ x=0 ∧ A *ᵥ x=y) :
    ∃ e : Fin (r+1)→I,minor A e v≠0 :=
  exists_nonzero_minor_of_independent_rows _ (independent_augmented_of_restricted_surjective A hv hs)

end Rank

def cofactor (A : Matrix (Fin r) I ℝ) (e : Fin (r+1)→I) (j : Fin (r+1)) : ℝ :=
  (-1)^(j:ℕ)*(A.submatrix id (e ∘ j.succAbove)).det

theorem minor_cofactor_expansion (A : Matrix (Fin r) I ℝ) (e : Fin (r+1)→I) (v : I→ℝ) :
    minor A e v=∑ j,v (e j)*cofactor A e j := by
  rw [minor,Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hE : (((augmented A v).submatrix id e).submatrix Fin.succ j.succAbove)=
      (A.submatrix id (e ∘ j.succAbove)) := rfl
  rw [hE]
  change (-1)^(j:ℕ)*v (e j)*_ = _
  unfold cofactor
  ring

theorem minor_row (A : Matrix (Fin r) I ℝ) (e : Fin (r+1)→I) (i : Fin r) :
    minor A e (A.row i)=0 := by
  refine Matrix.det_zero_of_row_eq (show (0 : Fin (r+1))≠i.succ from by intro H; have h := congrArg Fin.val H; simp at h) ?_
  ext j
  rfl

def minorLinear (A : Matrix (Fin r) I ℝ) (e : Fin (r+1)→I) : (I→ℝ)→ₗ[ℝ]ℝ where
  toFun := minor A e
  map_add' v w := by simp only [minor_cofactor_expansion,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' t v := by simp [minor_cofactor_expansion,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem minor_zero_on_row_span (A : Matrix (Fin r) I ℝ) (e : Fin (r+1)→I)
    {v : I→ℝ} (hv : v∈Submodule.span ℝ (Set.range A.row)) :
    minor A e v=0 := by
  have H : Submodule.span ℝ (Set.range A.row)≤(minorLinear A e).ker := by
    apply (Submodule.span_le).mpr
    rintro _ ⟨i,rfl⟩
    exact minor_row A e i
  exact H hv

end MultiplicativeConvolutions.ActualRowMinors
