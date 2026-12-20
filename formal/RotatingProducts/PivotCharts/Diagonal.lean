import RotatingProducts.PivotCharts.Minors

/-! The largest minor of a sorted diagonal matrix is the product
of the first entries, including the top exterior degree. -/

noncomputable section

namespace PivotCharts

open Matrix RotatingProducts Finset

variable {K : Type*} [NormedField K] {n : ℕ} (X : Chart K n) (k : Fin n)

theorem first_minor :
    ∃ I : Row n (k.val + 1),
      ‖((diagonal X.d).submatrix I I).det‖ = X.mass (k.val + 1) := by
  let I := Fin.castLE (show k.val + 1 ≤ n from k.isLt)
  have hi : Function.Injective I := Fin.castLE_injective _
  have he : univ.image I = univ.filter (fun i : Fin n => i.val < k.val + 1) := by
    ext i
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      exact t.isLt
    · intro h
      exact ⟨⟨i.val, h⟩, rfl⟩
  refine ⟨I, ?_⟩
  rw [submatrix_diagonal X.d I hi, det_diagonal, norm_prod,
      Chart.mass, ← he, prod_image hi.injOn]
  rfl

theorem leading (I : Row n (k.val + 1)) (hI : Function.Injective I) :
    (∏ t, X.scale (I t)) ≤ X.mass (k.val + 1) := by
  by_cases h : k.val + 1 < n
  · let l : Fin n := ⟨k.val + 1,h⟩
    have he : univ.filter (fun i : Fin n => i.val < k.val + 1) = Iio l := by
      ext i
      simp [Fin.lt_def, l]
    rw [Chart.mass, he]
    exact leading_product X.scale_pos X.order l hI
  · have hk : k.val + 1 = n := by omega
    have hi : univ.image I = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injective _ hI]
      simp [hk]
    rw [← prod_image hI.injOn, hi, Chart.mass, hk, filter_true_of_mem]
    exact fun i _ => i.isLt

theorem diagonal_bound :
    MinorBound (diagonal X.d) k (X.mass (k.val + 1)) := by
  intro I J
  let A := (diagonal X.d).submatrix I J
  by_cases hn : A.det = 0
  · rw [hn, norm_zero]
    exact (X.mass_pos _).le
  have hi : Function.Injective I := by
    intro a b h
    by_contra he
    refine hn (det_zero_of_row_eq he ?_)
    ext j
    simp [A, h]
  let T (σ : Equiv.Perm (Fin (k.val + 1))) :=
    σ.sign • ∏ i, A (σ i) i
  have matchIndex (σ) (hσ : T σ ≠ 0) (i) : I (σ i) = J i := by
    by_contra h
    have hz : A (σ i) i = 0 := diagonal_apply_ne _ h
    exact hσ (by simp [T, prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) hz])
  obtain ⟨σ,hσ⟩ : ∃ σ, T σ ≠ 0 := by
    by_contra! h
    apply hn
    rw [det_apply]
    exact sum_eq_zero fun σ _ => h σ
  have hsingle : A.det = T σ := by
    rw [det_apply]
    change (∑ τ, T τ) = T σ
    apply sum_eq_single_of_mem σ (mem_univ σ)
    intro τ _ hτ
    by_contra h
    exact hτ (Equiv.ext fun i => hi ((matchIndex τ h i).trans (matchIndex σ hσ i).symm))
  have he : (∏ i, A (σ i) i) = ∏ i, X.d (I i) := by
    rw [← Equiv.prod_comp σ (fun i => X.d (I i))]
    apply prod_congr rfl
    intro i _
    simp [A, matchIndex σ hσ i]
  change ‖A.det‖ ≤ _
  rw [hsingle]
  have hz : ‖T σ‖ = ∏ t, X.scale (I t) := by
    unfold T
    rw [he]
    rcases Int.units_eq_one_or σ.sign with h|h <;>
      simp [h, Units.smul_def, norm_prod, Chart.scale]
  rw [hz]
  exact leading X k I hi

end PivotCharts
