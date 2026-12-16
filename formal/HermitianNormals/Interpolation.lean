import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Lifting simultaneous equations over a truncated valuation ring.
The row test is stated for evaluation maps, so it does not need the
source to be a free module. -/

namespace HermitianNormals
variable {R V W : Type*} [CommRing R]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem lift_to_order (A : V →ₗ[R] W) (p : R)
    (surj : ∀ y : W, ∃ x z, y = A x + p • z) (n : ℕ) (y : W) :
    ∃ x z, y = A x + p^n • z := by
  induction n with
  | zero => exact ⟨0, y, by simp⟩
  | succ n ih =>
    obtain ⟨x, z, hz⟩ := ih
    obtain ⟨u, v, hv⟩ := surj z
    exact ⟨x+p^n • u, v, by
      rw [hz, hv, smul_add, smul_smul, map_add, map_smul, add_assoc, pow_succ]⟩

theorem correct (A : V →ₗ[R] W) {p : R} {n : ℕ}
    (nil : p^n = 0)
    (surj : ∀ y : W, ∃ x z, y = A x + p • z)
    {x : V} {y : W} (init : A x = p • y) :
    ∃ u, A (x + p • u) = 0 := by
  obtain ⟨u, z, hz⟩ := lift_to_order A p surj n y
  rw [nil, zero_smul, add_zero] at hz
  exact ⟨-u, by rw [map_add, map_smul, map_neg, init, hz, smul_neg, add_neg_cancel]⟩

/-- One unit pivot and vanishing two-row minors imply that the pivot
equation suffices at a root, also in the presence of nilpotents. -/
theorem one_row (A B : V →ₗ[R] R) {v : V} (unit : IsUnit (A v))
    (minor : ∀ u, A v * B u = A u * B v) {u : V} (zero : A u = 0) :
    B u = 0 := by
  apply unit.mul_left_cancel
  rw [minor, zero, zero_mul, mul_zero]

/-- The single correction works at every chosen root and in every row. -/
theorem interpolate {I J : Type*} (A : V →ₗ[R] (I → R))
    (B : I → J → V →ₗ[R] R) {p : R} {n : ℕ} (nil : p^n = 0)
    (surj : ∀ y : I → R, ∃ x z, y = A x + p • z)
    (pivot : ∀ i, ∃ v, IsUnit (A v i) ∧
      ∀ j u, A v i * B i j u = A u i * B i j v)
    {x : V} {y : I → R} (init : A x = p • y) :
    ∃ u, ∀ i j, B i j (x + p • u) = 0 := by
  obtain ⟨u, hu⟩ := correct A nil surj init
  refine ⟨u, fun i j => ?_⟩
  obtain ⟨v, hv, hm⟩ := pivot i
  apply hv.mul_left_cancel
  rw [hm j, hu, Pi.zero_apply, zero_mul, mul_zero]

end HermitianNormals
