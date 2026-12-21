import CircleLists.Ordered.Products

/-! The telescoping identity is entrywise, whereas the conclusion is in Loewner order. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z W C : Type*} [Fintype Z] [Fintype W]

def nested (L : List (Mask Z W C)) := L.Pairwise Mask.precedes

def surplus (T : Matrix Z W ℂ) : List (Mask Z W C) → Matrix Z Z ℂ
| [] => 0
| P :: L => P.correction (masked T L) + surplus T L

variable (T : Matrix Z W ℂ) {L : List (Mask Z W C)}

theorem surplus_psd (L : List (Mask Z W C)) : (surplus T L).PosSemidef := by
  induction L with
  | nil => exact PosSemidef.zero
  | cons P L ih => exact (P.correction_psd (masked T L)).add ih

theorem drop_common (h : nested L) : kernel T L - gram (masked T L) = surplus T L := by
  induction L with
  | nil =>
    have he : kernel T ([] : List (Mask Z W C)) = gram T :=
      Matrix.ext fun _ _ => kernel_separated T (L:=[]) (by simp)
    rw [he,masked,sub_self,surplus]
  | cons P L ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    rw [surplus,←ih ht]
    ext z y
    rw [Matrix.add_apply,Matrix.sub_apply,Matrix.sub_apply]
    by_cases he : P.cell z = P.cell y
    · rw [kernel_common T he,masked,P.same_cell _ he]
      ring
    · have hL : ∀ Q ∈ L, Q.cell z ≠ Q.cell y := fun Q hQ => hh Q hQ he
      have hP : ∀ Q ∈ P :: L, Q.cell z ≠ Q.cell y := by
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl|hQ
        · exact he
        · exact hL Q hQ
      rw [kernel_separated T hP,kernel_separated T hL,P.cross_zero _ he]
      ring

theorem diagonal_squares (h : nested L) : gram (masked T L) ≤ kernel T L := by
  rw [Matrix.le_iff,drop_common T h]
  exact surplus_psd T L

theorem kernel_psd (h : nested L) : (kernel T L).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp ((gram_psd _).nonneg.trans (diagonal_squares T h))

end CircleLists.Ordered
