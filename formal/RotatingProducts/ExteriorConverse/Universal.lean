import RotatingProducts.ExteriorConverse.Column

/-! Every maximizing column choice works simultaneously against all
comparable matrices with uniformly bounded quotient. -/

noncomputable section

namespace ExteriorConverse

open RotatingProducts Matrix PivotCharts

variable {K : Type*} [NormedField K] {n : ℕ} {k : Fin n} {C D : ℝ}

/-- A witness chosen from the first matrix alone. The same witness
is tested on every allowed second matrix. -/
def Universal (A : Square K n) (C D L : ℝ) : Prop :=
  ∀ k : Fin n, ∃ I J : Row n (k.val+1),
    let v := column A J
    let u := coeff v 1 I
    u ≠ 0 ∧ ‖u‖ = exteriorSize A (k.val+1) ∧
    Test A (exteriorSize A) L k v u ∧
    ∀ B : Square K n, Related n C (exteriorSize A) (exteriorSize B) →
      BoundedEntries (B⁻¹ * A) D → Test B (exteriorSize B) L k v u

/-- For every degree choose any largest minor of A. The corresponding
column vector of the exterior power is the desired witness. -/
theorem optimal_columns (hc : 1 ≤ C) (hd : 0 ≤ D) (A : Square K n) (ha : A.det ≠ 0) :
    Universal A C D (scaleCost n D * C) := by
  intro k
  obtain ⟨I,J,he⟩ := (size_spec A k).2
  let v := column A J
  let u := coeff v 1 I
  have hu : ‖u‖ = exteriorSize A (k.val+1) := by
    unfold u v
    rw [column_coeff, one_mul, he]
  have hn : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ size_pos ha k)
  have hs := scaleCost_one (n := n) hd
  refine ⟨I,J,hn,hu,?_,?_⟩
  · intro T
    rw [column_coeff, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha)]
    change _ ≤ _ * ‖u‖
    rw [hu]
    exact mul_le_mul_of_nonneg_right
      (((one_bound K k) T J).trans (one_le_mul_of_one_le_of_one_le hs hc)) (size_nonneg _ _)
  intro B comp hq T
  rw [column_coeff]
  change _ ≤ _ * ‖u‖
  rw [hu, mul_assoc]
  exact mul_le_mul ((bounded_minor hd hq k) T J) (comp _ k.isLt).2
    (size_nonneg _ _) (zero_le_one.trans hs)

end ExteriorConverse
