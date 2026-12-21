import CircleLists.Ordered.Masks

/-! Exact entries of the positive block correction at a single partition. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z W C : Type*} [Fintype Z] [Fintype W]

namespace Mask

variable (P : Mask Z W C) (T : Matrix Z W ℂ)

theorem select_cell (z y : Z) : P.correction T z y = P.cellLoss T (P.cell z) z y := by
  rw [correction,Matrix.sum_apply]
  apply sum_eq_single_of_mem (P.cell z) (mem_image.mpr ⟨z,mem_univ _,rfl⟩)
  intro c _ hc
  rw [cellLoss,Matrix.sum_apply]
  apply sum_eq_zero
  intro w _
  rw [Matrix.smul_apply,vecMulVec_apply]
  simp [fragment,hc.symm]

theorem cross_zero {z y : Z} (h : P.cell z ≠ P.cell y) :
    P.correction T z y = 0 := by
  rw [P.select_cell T]
  rw [cellLoss,Matrix.sum_apply]
  apply sum_eq_zero
  intro w _
  rw [Matrix.smul_apply,vecMulVec_apply]
  simp [fragment,h.symm]

theorem same_cell {z y : Z} (h : P.cell z = P.cell y) :
    P.correction T z y = gram T z y - gram (P.act T) z y := by
  rw [P.select_cell T,cellLoss,Matrix.sum_apply,gram_apply,gram_apply,
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp only [Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,fragment,if_true,
    act_apply,atPin,←h,cost,smul_eq_mul,Complex.ofReal_sub,
    Complex.ofReal_one,←Complex.mul_conj,Complex.star_def,map_mul]
  ring

/-- The order comparison is visibly a sum of Gram matrices, one per cell. -/
theorem diagonal_comparison :
    gram (P.act T) ≤ Matrix.of (fun z y =>
      if P.cell z = P.cell y then gram T z y else gram (P.act T) z y) := by
  rw [Matrix.le_iff]
  convert P.correction_psd T using 1
  ext z y
  rw [Matrix.sub_apply,Matrix.of_apply]
  split
  · exact (P.same_cell T ‹_›).symm
  · exact (sub_self _).trans (P.cross_zero T ‹_›).symm

end Mask

end CircleLists.Ordered
