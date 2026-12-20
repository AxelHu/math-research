import RotatingProducts.PivotCharts.Diagonal

/-! Compare the intrinsic exterior size with the leading diagonal
product. All constants are uniform over the underlying normed field. -/

noncomputable section

namespace PivotCharts

open Matrix RotatingProducts Finset

variable {K : Type*} [NormedField K] {n : ℕ} (A : Square K n)

theorem largest_minor (k : Fin n) :
    ∃ b : ℝ, MinorBound A k b ∧
      ∃ I J : Row n (k.val + 1), b = ‖(A.submatrix I J).det‖ := by
  let D := Row n (k.val + 1)
  let L (t : D × D) := ‖(A.submatrix t.1 t.2).det‖
  let u : D := fun _ => k
  obtain ⟨⟨i,j⟩, _, h⟩ := exists_max_image (univ : Finset (D × D)) L
    ⟨(u,u), mem_univ _⟩
  exact ⟨L (i,j), fun I J => h (I,J) (mem_univ _), i, j, rfl⟩

/-- The maximum modulus of a minor, with the zeroth size equal to one. -/
def exteriorSize : ℕ → ℝ
  | 0 => 1
  | l+1 => if h : l < n then (largest_minor A ⟨l,h⟩).choose else 0

theorem size_spec (k : Fin n) :
    MinorBound A k (exteriorSize A (k.val + 1)) ∧
      ∃ I J : Row n (k.val + 1), exteriorSize A (k.val + 1) = ‖(A.submatrix I J).det‖ := by
  rw [exteriorSize, dif_pos k.isLt]
  exact (largest_minor A k).choose_spec

theorem size_nonneg (l : ℕ) : 0 ≤ exteriorSize A l := by
  cases l with
  | zero => exact zero_le_one
  | succ i =>
    by_cases h : i < n
    · obtain ⟨I,J,he⟩ := (size_spec A ⟨i,h⟩).2
      exact he.symm ▸ norm_nonneg _
    · rw [exteriorSize, dif_neg h]

variable {A} {C : ℝ} {X : Chart K n}

theorem MinorBound.size_le {k : Fin n} {b : ℝ} (h : MinorBound A k b) :
    exteriorSize A (k.val + 1) ≤ b := by
  obtain ⟨I,J,he⟩ := (size_spec A k).2
  rw [he]
  exact h I J

theorem diagonal_size (X : Chart K n) (k : Fin n) :
    exteriorSize (diagonal X.d) (k.val + 1) = X.mass (k.val + 1) := by
  refine le_antisymm (diagonal_bound X k).size_le ?_
  obtain ⟨I,hI⟩ := first_minor X k
  rw [← hI]
  exact (size_spec _ _).1 I I

/-- A change of coordinates on both sides costs at most the square
of the uniform one-sided exterior bound, in either direction. -/
theorem size_comparison (hc : 0 ≤ C) (hX : X.Bounded C) (l : ℕ) (hl : l ≤ n) :
    X.mass l ≤ scaleCost n C ^ 2 * exteriorSize X.matrix l ∧
    exteriorSize X.matrix l ≤ scaleCost n C ^ 2 * X.mass l := by
  cases l with
  | zero =>
    have hu : 1 ≤ scaleCost n C ^ 2 := one_le_pow₀ (scaleCost_one hc)
    simp [Chart.mass, exteriorSize, hu]
  | succ i =>
    let k : Fin n := ⟨i,hl⟩
    have h := ((size_spec X.matrix k).1.both (size_nonneg _ _) hc hX.Q' hX.P).size_le
    have he : X.Q' * X.matrix * X.P = diagonal X.d := by
      rw [Chart.matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, X.q'q,
        one_mul, Matrix.mul_assoc, X.p'p, mul_one]
    rw [he, diagonal_size] at h
    exact ⟨h, ((diagonal_bound X k).both (X.mass_pos _).le hc hX.Q hX.P').size_le⟩

end PivotCharts
