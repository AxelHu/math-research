import PhaseScales.Stability

/-!
# Bounds and conjugate stability for bordered matrices

A bordered matrix has rank at most twice the number of original
variables, regardless of the number of redundant constraints.
-/

namespace PhaseScales

open Module LinearMap Matrix

variable {K I J : Type*}

theorem augmented_symm [Zero K] {D : Matrix I I K} (h : D.IsSymm) (M : Matrix J I K) :
    (augmented D M).IsSymm := by
  show (augmented D M).transpose = _
  rw [augmented, fromBlocks_transpose, h.eq, transpose_transpose, transpose_zero]

variable [Fintype I] [Fintype J]

theorem augmented_rank_bound [Field K] (D : Matrix I I K) (M : Matrix J I K) :
    (augmented D M).rank ≤ 2 * Fintype.card I := by
  rw [augmented_rank]
  have h₁ := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₁
  have h₂ := (constrainedForm D M).finrank_range_add_finrank_ker
  change finrank K (range (constrainedForm D M)) + 2 * finrank K (range M.mulVecLin) ≤ _
  omega

variable {p C : ℕ} {t : ZMod p}

omit [Fintype I] [Fintype J] in
theorem spec_augmented (ht : t ^ 2 = 2) (D : Matrix I I OrderTwo) (M : Matrix J I OrderTwo) :
    spec ht (augmented D M) = augmented (spec ht D) (spec ht M) := by
  unfold spec augmented
  rw [fromBlocks_map, transpose_map, Matrix.map_zero _ (map_zero _)]

variable [Fact p.Prime]

theorem spec_augmented_bound (ht : t ^ 2 = 2) (D : Matrix I I OrderTwo)
    (M : Matrix J I OrderTwo) :
    (spec ht (augmented D M)).rank ≤ 2 * Fintype.card I := by
  rw [spec_augmented]
  exact augmented_rank_bound _ _

/-- Equality of the two constrained ranks. Stability of the constraint
matrix itself is automatic for matrices with integer entries. -/
theorem constrained_rank_eq (ht : t ^ 2 = 2)
    (D : Matrix I I OrderTwo) (hs : D.IsSymm)
    (M : Matrix J I OrderTwo) (hm : spec ht M = spec (neg_root ht) M)
    (hC : 0 < C) (h : ∀ j, ∑ i, weight (augmented D M i j) ≤ C)
    (hp : (C ^ (2 * Fintype.card I)) ^ 2 < p) :
    finrank (ZMod p) (range (constrainedForm (spec ht D) (spec ht M))) =
      finrank (ZMod p) (range (constrainedForm (spec (neg_root ht) D) (spec ht M))) := by
  have hr := spec_rank_eq ht (augmented D M) (augmented_symm hs M) hC h hp
    (spec_augmented_bound ht D M) (spec_augmented_bound (neg_root ht) D M)
  rw [spec_augmented, spec_augmented, ← hm] at hr
  rw [constrained_rank_eq_sub, constrained_rank_eq_sub, hr]

end PhaseScales
