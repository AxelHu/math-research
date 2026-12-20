import RotatingProducts.ExteriorConverse.Universal

/-! Initial column sets give a full flag. This file estimates a
coordinate from below on each exterior level and computes the exact
diagonal factor acting on those columns. -/

noncomputable section

namespace ExteriorConverse

open RotatingProducts Matrix PivotCharts Finset

variable {K : Type*} [NormedField K] {n : ℕ} {C : ℝ} {X : Chart K n}

def initial (k : Fin n) : Row n (k.val+1) :=
  Fin.castLE (show k.val+1 ≤ n from k.isLt)

theorem initial_inj (k : Fin n) : Function.Injective (initial k) :=
  Fin.castLE_injective _

theorem initial_unit (K : Type*) [NormedField K] (k : Fin n) :
    ∃ i I, 1 ≤ ‖exteriorEntry (columns K (initial k)) 1 i I‖ := by
  let J := initial k
  refine ⟨J 0, Fin.tail J, ?_⟩
  unfold exteriorEntry
  rw [Fin.cons_self_tail]
  change 1 ≤ ‖((1 : Square K n).submatrix J J).det‖
  rw [submatrix_one J (initial_inj k), det_one, norm_one]

theorem initial_large (hc : 0 ≤ C) (hX : X.Bounded C) (k : Fin n) :
    ∃ I, 1 ≤ scaleCost n C * ‖coeff (column X.Q (initial k)) 1 I‖ := by
  obtain ⟨c, hc', i, L, h⟩ :=
    exterior_pivot hc hX.Q' X.q'q _ (initial_unit K k)
  let I : Row n (k.val+1) := Fin.cons i L
  refine ⟨I, ?_⟩
  rw [column_coeff, one_mul]
  change 1 ≤ ‖c * (X.Q.submatrix I (initial k)).det‖ at h
  rw [norm_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))

theorem initial_product (X : Chart K n) (k : Fin n) :
    ‖∏ t, X.d (initial k t)‖ = X.mass (k.val+1) := by
  have hi := initial_inj k
  have he : univ.image (initial k) = univ.filter (fun i : Fin n => i.val < k.val+1) := by
    ext i
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      exact t.isLt
    · intro h
      exact ⟨⟨i.val, h⟩, rfl⟩
  rw [norm_prod, Chart.mass, ← he, prod_image hi.injOn]
  rfl

theorem initial_scale (X : Chart K n) (k : Fin n) (T : Square K n)
    (I : Row n (k.val+1)) :
    ‖(T.submatrix I (initial k)).det‖ * X.mass (k.val+1) =
    ‖((T * diagonal X.d).submatrix I (initial k)).det‖ := by
  have he : (T * diagonal X.d).submatrix I (initial k) =
      T.submatrix I (initial k) * diagonal (X.d ∘ initial k) := by
    ext i j
    simp [mul_diagonal]
  rw [he, det_mul, det_diagonal, norm_mul, ← initial_product]
  rfl

end ExteriorConverse
