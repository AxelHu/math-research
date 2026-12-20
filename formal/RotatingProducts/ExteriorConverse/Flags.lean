import RotatingProducts.ExteriorConverse.Initial

/-! A single basis of the first matrix works for the complete family of
second matrices, in all exterior degrees. -/

noncomputable section

namespace ExteriorConverse

open RotatingProducts Matrix PivotCharts

variable {K : Type*} [NormedField K] {n : ℕ} {b C D : ℝ} {X : Chart K n}

def flagCost (n : ℕ) (b C D : ℝ) : ℝ :=
  scaleCost n (n * (D * b)) * (C * scaleCost n b ^ 2) * scaleCost n b

theorem flag_test (hb : 0 ≤ b) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hX : X.Bounded b) (B : Square K n) (hB : BoundedEntries (B⁻¹ * X.matrix) D)
    (hsize : Related n C (exteriorSize X.matrix) (exteriorSize B))
    (k : Fin n) {u : K} (hu : 1 ≤ scaleCost n b * ‖u‖) :
    Test B (exteriorSize B) (flagCost n b C D) k (column X.Q (initial k)) u := by
  have hscale := ((hsize _ k.isLt).2).trans
    (mul_le_mul_of_nonneg_left (size_comparison hb hX _ k.isLt).2 hc)
  have step := hB.mul hX.P hd
  have he : B⁻¹ * X.matrix * X.P = B⁻¹ * X.Q * diagonal X.d := by
    rw [Chart.matrix, Matrix.mul_assoc, Matrix.mul_assoc _ X.P', X.p'p, mul_one,
      ← Matrix.mul_assoc]
  rw [he] at step
  have hn : 0 ≤ (n : ℝ) * (D * b) := by positivity
  have hsc := zero_le_one.trans (scaleCost_one (n := n) hb)
  have hm := zero_le_one.trans (scaleCost_one (n := n) hn)
  intro T
  rw [column_coeff]
  calc
    _ ≤ ‖((B⁻¹ * X.Q).submatrix T (initial k)).det‖ *
        (C * (scaleCost n b ^ 2 * X.mass (k.val+1))) :=
      mul_le_mul_of_nonneg_left hscale (norm_nonneg _)
    _ = ‖(((B⁻¹ * X.Q) * diagonal X.d).submatrix T (initial k)).det‖ *
        (C * scaleCost n b ^ 2) := by rw [← initial_scale]; ring
    _ ≤ scaleCost n (n * (D * b)) * (C * scaleCost n b ^ 2) :=
      mul_le_mul_of_nonneg_right (bounded_minor hn step k T _) (by positivity)
    _ ≤ _ := by
      unfold flagCost
      rw [mul_assoc _ (scaleCost n b)]
      exact le_mul_of_one_le_right (by positivity) hu

/-- A simultaneous full flag. The initial columns of Q define all
the witnesses. Q, its inverse and each normalizing index I are
selected before the second matrix. -/
def FullFlag (A : Square K n) (C D L : ℝ) : Prop :=
  ∃ Q : Square K n, Q.det ≠ 0 ∧
    BoundedEntries Q n.factorial ∧ BoundedEntries Q⁻¹ n.factorial ∧
    ∀ k : Fin n, ∃ I : Row n (k.val+1),
      let v := column Q (initial k)
      let u := coeff v 1 I
      u ≠ 0 ∧ Test A (exteriorSize A) L k v u ∧
      ∀ B : Square K n, Related n C (exteriorSize A) (exteriorSize B) →
        BoundedEntries (B⁻¹ * A) D → Test B (exteriorSize B) L k v u

theorem full_flag (hc : 1 ≤ C) (hd : 1 ≤ D) (A : Square K n) (ha : A.det ≠ 0) :
    FullFlag A C D (flagCost n n.factorial C D) := by
  obtain ⟨X,rfl,hX⟩ := factorial_chart A ha
  refine ⟨X.Q, det_ne_zero_of_left_inverse X.q'q, hX.Q, ?_, ?_⟩
  · rw [inv_eq_left_inv X.q'q]
    exact hX.Q'
  intro k
  have hb : 0 ≤ (n.factorial : ℝ) := by positivity
  have hc' := zero_le_one.trans hc
  have hd' := zero_le_one.trans hd
  obtain ⟨I,hI⟩ := initial_large hb hX k
  have hu : coeff (column X.Q (initial k)) 1 I ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hI
    exact zero_lt_one.not_ge hI
  refine ⟨I,hu,?_,fun B hB hq => flag_test hb hc' hd' hX B hq hB k hI⟩
  have hid : BoundedEntries (X.matrix⁻¹ * X.matrix) D := by
    rw [inv_eq_left_inv X.inverse_matrix, X.inverse_matrix]
    exact Bound.one hd
  apply flag_test hb hc' hd' hX X.matrix hid _ k hI
  intro l _
  have h := le_mul_of_one_le_left (size_nonneg X.matrix l) hc
  exact ⟨h,h⟩

end ExteriorConverse
