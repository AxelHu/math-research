module
public import PriceMixed.Block

@[expose] public section

/-!
# Removing the right block and selecting nonzero polar entries
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Matrix
open scoped BigOperators

variable {K W I J L : Type*} [Field K] [AddCommGroup W] [Module K W]
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq L]

/-- Multiplying by a diagonal of polar entries loses no rank on any
set of rows on which these entries do not vanish. -/
theorem selected_le (P : Matrix L I K) (c : L → K) (R : Finset L)
    (hr : ∀ j ∈ R, c j ≠ 0) :
    (P.submatrix (fun j : R => j.val) id).rank ≤ (diagonal c * P).rank := by
  let S : Matrix R L K := Matrix.of fun i j => if i.val = j then (c j)⁻¹ else 0
  have he : S * (diagonal c * P) = P.submatrix (fun j : R => j.val) id := by
    ext i k
    rw [Matrix.mul_apply]
    simp only [S, Matrix.of_apply, ite_mul, zero_mul, Matrix.diagonal_mul,
      sum_ite_eq, mem_univ, ite_true, Matrix.submatrix_apply, id_eq]
    exact inv_mul_cancel_left₀ (hr i.val i.property) _
  rw [← he]
  exact Matrix.rank_mul_le_right _ _

/-- If the second matrix is invertible, the rank bound on the
interaction gives the same bound on the selected rows of the first. -/
theorem selected_entries (P : Matrix L I K) (N : Matrix L J K)
    (hn : Function.Bijective N.mulVec) (H : L → W →ₗ[K] (W →ₗ[K] K))
    (r t : W) (R : Finset L) (hr : ∀ j ∈ R, H j r t ≠ 0) :
    (P.submatrix (fun j : R => j.val) id).rank ≤ (entries P N H r t).rank := by
  classical
  obtain ⟨M, hm, _⟩ := scalar_inverse hn
  have he : Mᵀ * entries P N H r t = diagonal (fun i => H i r t) * P := by
    rw [entries, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hm, Matrix.transpose_one,
      Matrix.one_mul]
  refine (selected_le P (fun i => H i r t) R hr).trans ?_
  rw [← he]
  exact Matrix.rank_mul_le_right _ _

variable [DecidableEq I] [DecidableEq J] [Fintype W] [Fintype K]

/-- A scalar rank estimate on the rows of C witnessed by a common
nonzero polar entry, in the notation of the block argument. -/
theorem selected_charge {χ : K → ℂ} (hχ : Character χ)
    (P : Matrix L I K) (N : Matrix L J K) (hn : Function.Bijective N.mulVec)
    {Q : L → W → K} {H : L → W →ₗ[K] (W →ₗ[K] K)} (h : ∀ j, Polar (Q j) (H j))
    (d : L → W) {f : (I → W) → ℂ} {g : (J → W) → ℂ}
    (hf : Disk f) (hg : Disk g) {a : ℕ} {l : ℝ}
    (hm : Real.exp (-(2 ^ a * l)) ≤ ‖𝔼 z, block P N χ Q d f g z‖)
    (r t : W) (R : Finset L) (hr : ∀ j ∈ R, H j r t ≠ 0) :
    ((P.submatrix (fun j : R => j.val) id).rank : ℝ) * Real.log (Fintype.card K) ≤
      2 * 2 ^ a * l := by
  have hl : 0 ≤ Real.log (Fintype.card K) :=
    Real.log_nonneg (by exact_mod_cast Fintype.one_lt_card.le)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hl) (entries_charge hχ P N h d hf hg hm r t)
  exact_mod_cast selected_entries P N hn H r t R hr

end
end PhasePrices.Mixed
