import CircleLists.Ordered.Average

/-! Entrywise formula for the averaged operator and the product indexed only by separating cells. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

namespace Weights

variable {Z W C I : Type*} [Fintype I] (P : Weights I) (T : Matrix Z W ℂ)
variable (L : I → List (Mask Z W C))

def amplitude (z : Z) (w : W) := ∑ i, P.p i • full (L i) z w
def pairFactor (z y : Z) (w : W) := ∑ i, P.p i • surviving (L i) z y w
def transform := Matrix.of fun z w => T z w * P.amplitude L z w

theorem transform_avg : P.transform T L = P.avg (fun i => masked T (L i)) := by
  ext z w
  rw [transform,Matrix.of_apply,amplitude,Finset.mul_sum,avg,Matrix.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,masked_apply,Complex.real_smul,Complex.real_smul]
  ring

variable [Fintype W]

def upperKernel := Matrix.of fun z y => ∑ w, T z w * conj (T y w) * P.pairFactor L z y w

theorem upperKernel_avg : P.upperKernel T L = P.avg (fun i => kernel T (L i)) := by
  ext z y
  rw [upperKernel,Matrix.of_apply,avg,Matrix.sum_apply]
  simp only [pairFactor,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,kernel_apply,Complex.real_smul,Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  rw [Complex.real_smul]
  ring

variable [Fintype Z]

theorem ordered_tt (h : ∀ i, nested (L i)) :
    gram (P.transform T L) ≤ P.upperKernel T L := by
  rw [transform_avg,upperKernel_avg]
  exact (P.jensen _).trans (P.mono (fun i => diagonal_squares T (h i)))

theorem upperKernel_psd (h : ∀ i, nested (L i)) : (P.upperKernel T L).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp ((gram_psd _).nonneg.trans (P.ordered_tt T L h))

end Weights

end CircleLists.Ordered
