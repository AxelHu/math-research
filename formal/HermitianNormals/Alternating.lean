import QuinticTangents.Obstruction
import Mathlib.Tactic.Ring

/-! The product at the heart of the normal-column test,
and the last coefficient projection. -/

namespace HermitianNormals

section
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Contract the decomposable bivector p ∧ b against a row. -/
def contract (p b : V) (w : V →ₗ[R] R) : V := w p • b - w b • p

theorem rank_one (A : V →ₗ[R] V →ₗ[R] R)
    {p : V} (h : A p = 0) (b : V) (w : V →ₗ[R] R) :
    A (contract p b w) = w p • A b := by
  simp [contract, h]

theorem product_minor (A : V →ₗ[R] V →ₗ[R] R)
    {p : V} (h : A p = 0) (b x y : V) (v w : V →ₗ[R] R) :
    A (contract p b v) x * A (contract p b w) y =
      A (contract p b w) x * A (contract p b v) y := by
  simp only [rank_one A h, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem normal (A : V →ₗ[R] V →ₗ[R] R) (alt : ∀ x, A x x = 0)
    {p : V} (h : A p = 0) (b : V) (w : V →ₗ[R] R) (r s : R) :
    A (contract p b w) (r • p + s • b) = 0 := by
  have bp := alt (b+p)
  simp only [map_add, h, alt, add_zero,
    zero_add] at bp
  simp [rank_one A h, alt, bp]

end

/-- The second projection through the critical order is made at ν/4
rather than ν. -/
theorem terminal {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (M : ℕ → V →ₗ[K] W) (v : ℕ → V) {ν r : ℕ}
    (νeq : ν = 4*r) (ram : ¬16 ∣ ν)
    (support : ∀ i, ¬4 ∣ i → M i = 0)
    (van : ∀ j < r, QuinticTangents.convolution M v j = 0) :
    ∀ j ≤ r, QuinticTangents.convolution M (QuinticTangents.lane v) j = 0 :=
  QuinticTangents.through_order M v support (by omega) van

end HermitianNormals
