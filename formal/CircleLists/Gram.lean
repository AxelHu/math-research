import CircleLists.Density

/-! Positive kernels from nonnegative combinations of partitions.
The proofs expand the quadratic forms, without assuming a Gram realization. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CircleLists

variable {I : Type*} [Fintype I]

def form (K : I → I → ℝ) (z : I → ℂ) : ℝ :=
  ∑ i, ∑ j, K i j * (z i * conj (z j)).re

theorem unit_form (z : I → ℂ) :
    form (fun _ _ => 1) z = ‖∑ i, z i‖ ^ 2 := by
  have hu : ∀ w : ℂ, ‖w‖ ^ 2 = (w * conj w).re := by
    intro w
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hu, map_sum, sum_mul]
  simp only [form, one_mul, mul_sum, Complex.re_sum]

omit [Fintype I] in
def sameCell (tag : I → ℕ) (i j : I) : ℝ :=
  if tag i = tag j then 1 else 0

theorem cell_form (tag : I → ℕ) (z : I → ℂ) :
    form (sameCell tag) z =
      ∑ l ∈ univ.image tag, ‖∑ i, if tag i = l then z i else 0‖ ^ 2 := by
  have hsplit (i j : I) :
      sameCell tag i j * (z i * conj (z j)).re =
        ∑ l ∈ univ.image tag,
          ((if tag i = l then z i else 0) *
            conj (if tag j = l then z j else 0)).re := by
    rw [sum_eq_single_of_mem (tag i) (mem_image_of_mem tag (mem_univ i))]
    · by_cases h : tag i = tag j
      · simp [sameCell, h]
      · simp [sameCell, h, Ne.symm h]
    · intro l _ hl
      simp [Ne.symm hl]
  unfold form
  simp_rw [hsplit]
  simp_rw [← unit_form]
  unfold form
  simp only [one_mul]
  rw [sum_comm (s := univ.image tag)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cell_nonneg (tag : I → ℕ) (z : I → ℂ) : 0 ≤ form (sameCell tag) z := by
  rw [cell_form]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] in
/-- The final constant kernel and consecutive nonnegative increments. -/
def treeGram (tag : ℕ → I → ℕ) (p : ℕ → ℝ) (n : ℕ) (i j : I) : ℝ :=
  p n + ∑ k ∈ range n, (p k - p (k+1)) * sameCell (tag k) i j

omit [Fintype I] in
theorem treeGram_diag (tag : ℕ → I → ℕ) (p : ℕ → ℝ) (n : ℕ) (i : I) :
    treeGram tag p n i i = p 0 := by
  simp only [treeGram, sameCell, if_true, mul_one, sum_range_sub']
  ring

theorem treeGram_nonneg (tag : ℕ → I → ℕ) (p : ℕ → ℝ) (n : ℕ)
    (hp : 0 ≤ p n) (hd : ∀ k < n, p (k+1) ≤ p k) (z : I → ℂ) :
    0 ≤ form (treeGram tag p n) z := by
  have h : form (treeGram tag p n) z = p n * form (fun _ _ => 1) z +
      ∑ k ∈ range n, (p k - p (k+1)) * form (sameCell (tag k)) z := by
    simp only [form, treeGram, add_mul, sum_add_distrib, sum_mul, one_mul, mul_sum,
      mul_assoc]
    congr 1
    rw [sum_comm (s := range n)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h, unit_form]
  exact add_nonneg (mul_nonneg hp (sq_nonneg _)) (sum_nonneg fun k hk =>
    mul_nonneg (sub_nonneg.mpr (hd k (mem_range.mp hk))) (cell_nonneg _ _))

end CircleLists
