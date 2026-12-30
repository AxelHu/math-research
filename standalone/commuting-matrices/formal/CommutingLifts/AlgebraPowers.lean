module
public import CommutingLifts.OrderWords

/-!
# Ordinary powers for all elements and all functionals
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {I : Ideal R} {P Y Z Y' Z' E : Matrix ι ι R}

private theorem extra_factor (p t z : R) (m n : ℕ) (ht : t ∈ I)
    (hz : z ∈ Ideal.span {p ^ (m - 1)} * I ^ (m - n)) :
    p * t * z ∈ Ideal.span {p ^ m} * I ^ (m + 1 - n) := by
  obtain ⟨x,hx,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
  have h : t * x ∈ I ^ (m + 1 - n) := by
    apply Ideal.pow_le_pow_right (show m + 1 - n ≤ 1 + (m - n) by omega)
    rw [pow_add, pow_one]
    exact Ideal.mul_mem_mul ht hx
  obtain ⟨y,he⟩ := pow_dvd_pow p (show m ≤ 1 + (m - 1) by omega)
  refine Ideal.mem_span_singleton_mul.mpr ⟨y * (t * x), Ideal.mul_mem_left _ _ h, ?_⟩
  rw [← mul_assoc, ← he, pow_add, pow_one]
  ring

theorem word_set_power (hP : IsLeftRegular P.det) (hY : Y * P = P * Y') (hZ : Z * P = P * Z')
    (h : Y * Z - Z * Y = P * E) (he : ∀ i j, E i j ∈ I)
    {m : ℕ} (u v : Fin m → ι) (W : Fin m → Matrix ι ι R)
    (hw : ∀ j, W j ∈ wordSet P.adjugate P.det I Y Z) :
    (columns u v W).det ∈ Ideal.span {P.det ^ (m - 1)} * I ^ (m - Fintype.card ι) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases ho : ∀ j, ∃ a, W j = P.adjugate * ordered Y Z a
    · choose a ha using ho
      rw [funext ha]
      exact presentation u v a hP hY hZ h he
    · push Not at ho
      obtain ⟨j,hj⟩ := ho
      obtain ⟨D,hd,heq⟩ := Or.resolve_left (hw j) (not_exists.mpr hj)
      rw [Nat.succ_sub_one, det_succ_column _ j]
      apply sum_mem
      intro i _
      rw [columns_apply, heq, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      apply Ideal.mul_mem_left
      exact extra_factor P.det _ _ m (Fintype.card ι) (hd _ _)
        (ih (u ∘ i.succAbove) (v ∘ i.succAbove) (W ∘ j.succAbove)
          (fun k => hw (j.succAbove k)))

/-- The divided bound for the entire two-generator algebra. -/
theorem algebra_presentation (hP : IsLeftRegular P.det) (hY : Y * P = P * Y') (hZ : Z * P = P * Z')
    (h : Y * Z - Z * Y = P * E) (he : ∀ i j, E i j ∈ I)
    {m : ℕ} (W : Fin m → Matrix ι ι R)
    (hw : ∀ j, W j ∈ Algebra.adjoin R ({Y,Z} : Set (Matrix ι ι R)))
    (f : Fin m → (Matrix ι ι R →ₗ[R] R)) :
    (Matrix.of fun i j => f i (P.adjugate * W j)).det ∈
      Ideal.span {P.det ^ (m - 1)} * I ^ (m - Fintype.card ι) := by
  have hs := fun j => word_span (divided P Y Z E h he)
    (adj_intertwines hP hY) (adj_intertwines hP hZ) (hw j)
  apply extend_cols (LinearMap.pi f) _ _ hs
  intro V hv
  exact dual_rows V (fun u v => word_set_power hP hY hZ h he u v V hv) f

/-- One ordinary power of the commutator ideal per extra column for
arbitrary elements of the algebra, with arbitrary linear observables. -/
theorem algebra_pair (h : ∀ i j, (Y * Z - Z * Y) i j ∈ I)
    {m : ℕ} (W : Fin m → Matrix ι ι R)
    (hw : ∀ j, W j ∈ Algebra.adjoin R ({Y,Z} : Set (Matrix ι ι R)))
    (f : Fin m → (Matrix ι ι R →ₗ[R] R)) :
    (Matrix.of fun i j => f i (W j)).det ∈ I ^ (m - Fintype.card ι) := by
  have hr : IsLeftRegular (1 : Matrix ι ι R).det := by rw [det_one]; exact isRegular_one.left
  simpa using algebra_presentation (P := 1) (Y := Y) (Z := Z) (E := Y * Z - Z * Y)
    (Y' := Y) (Z' := Z) hr (by simp) (by simp) (by simp) h W hw f

end Plane

end
end CommutingLifts
