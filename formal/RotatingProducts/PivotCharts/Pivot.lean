import RotatingProducts.PivotCharts.Bounds

/-! Complete pivoting, moving a maximal entry to the final coordinate. -/

noncomputable section

namespace PivotCharts

open Finset Matrix

variable {K : Type*} [NormedField K] {n : ℕ}

abbrev Split (n : ℕ) := Fin n ⊕ Fin 1

def corner (n : ℕ) : Split n := Sum.inr 0

theorem maximal_corner (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (hA : A ≠ 0) :
    ∃ r c : Split n ≃ Fin (n+1),
      A (r (corner n)) (c (corner n)) ≠ 0 ∧
      ∀ i j, ‖A (r i) (c j)‖ ≤ ‖A (r (corner n)) (c (corner n))‖ := by
  let e : Split n ≃ Fin (n+1) := finSumFinEquiv
  obtain ⟨⟨i,j⟩, _, hm⟩ := exists_max_image
    (univ : Finset (Fin (n + 1) × Fin (n + 1))) (fun p => ‖A p.1 p.2‖) univ_nonempty
  have hn : A i j ≠ 0 := by
    intro hz
    apply hA
    ext u v
    have h : ‖A u v‖ ≤ ‖A i j‖ := hm (u,v) (mem_univ _)
    rw [hz, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  let r := e.trans (Equiv.swap (e (corner n)) i)
  let c := e.trans (Equiv.swap (e (corner n)) j)
  have hr : r (corner n) = i := Equiv.swap_apply_left _ _
  have hc : c (corner n) = j := Equiv.swap_apply_left _ _
  refine ⟨r, c, ?_⟩
  rw [hr, hc]
  exact ⟨hn, fun u v => hm (r u, c v) (mem_univ _)⟩

theorem split_corner (A : Matrix (Split n) (Split n) K)
    (ha : A (corner n) (corner n) ≠ 0)
    (h : ∀ i j, ‖A i j‖ ≤ ‖A (corner n) (corner n)‖) :
    ∃ (S : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin 1) K)
        (L : Matrix (Fin 1) (Fin n) K) (a : K),
      Bound 1 U ∧ Bound 1 L ∧
      ∀ X : Factors K (Fin n), X.matrix = S → (X.border U L a).matrix = A := by
  let a := A (corner n) (corner n)
  let U : Matrix (Fin n) (Fin 1) K := Matrix.of fun i j => A.toBlocks₁₂ i j / a
  let L : Matrix (Fin 1) (Fin n) K := Matrix.of fun i j => A.toBlocks₂₁ i j / a
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hU : Bound 1 U := by
    intro i j
    change ‖A.toBlocks₁₂ i j / a‖ ≤ 1
    rw [norm_div, div_le_one hp]
    exact h _ _
  have hL : Bound 1 L := by
    intro i j
    change ‖A.toBlocks₂₁ i j / a‖ ≤ 1
    rw [norm_div, div_le_one hp]
    exact h _ _
  have eU : U * diagonal (fun _ => a) = A.toBlocks₁₂ := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact div_mul_cancel₀ _ ha
  have eL : diagonal (fun _ => a) * L = A.toBlocks₂₁ := by
    ext i j
    rw [Matrix.diagonal_mul, mul_comm]
    exact div_mul_cancel₀ _ ha
  have ea : diagonal (fun _ : Fin 1 => a) = A.toBlocks₂₂ := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.diagonal_apply_eq]
    rfl
  refine ⟨A.toBlocks₁₁ - U * A.toBlocks₂₁, U, L, a, hU, hL, ?_⟩
  intro X he
  rw [X.schur U L a he eU eL, ea, fromBlocks_toBlocks]

/-- The construction covers singular matrices as well. The all-zero
case prevents division by zero when the rank drops. -/
theorem factor_all (G : Limit K) (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    ∃ X : Factors K (Fin n), X.Bounded (G.cost n) ∧ X.matrix = A := by
  induction n with
  | zero =>
    refine ⟨Factors.empty, Factors.empty_bound (G.one _), ?_⟩
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    by_cases hz : A = 0
    · exact ⟨Factors.empty, Factors.empty_bound (G.one _), Factors.empty_matrix.trans hz.symm⟩
    obtain ⟨r, c, hn, hm⟩ := maximal_corner A hz
    obtain ⟨S, U, L, a, hU, hL, rebuild⟩ := split_corner (A.submatrix r c) hn hm
    obtain ⟨X, hX, he⟩ := ih S
    exact undo_permutation A r c _ (border_bound G hX hU hL a) (rebuild X he)

end PivotCharts
