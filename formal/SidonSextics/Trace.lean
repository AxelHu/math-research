import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two-point canonical trace: recovering a secant from a quadratic functional. -/

namespace SidonSextics
section
variable {ι K : Type*} [Field K]

/-- Entries of the two-point trace functional in the monomial basis. -/
def functional (a b : K) (P Q : ι → K) (i j : ι) := a * P i * P j + b * Q i * Q j

theorem principal_minor (a b : K) (P Q : ι → K) (i j : ι) :
    functional a b P Q i i * functional a b P Q j j -
      functional a b P Q i j * functional a b P Q j i =
    a*b*(P i * Q j - P j * Q i)^2 := by
  unfold functional
  ring

theorem two_points {a b : K} {P Q : ι → K} (ha : a ≠ 0) (hb : b ≠ 0)
    {i j : ι} (hd : P i * Q j - P j * Q i ≠ 0) :
    functional a b P Q i i * functional a b P Q j j -
      functional a b P Q i j * functional a b P Q j i ≠ 0 := by
  rw [principal_minor]
  exact mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hd)

/-- Proportional traces put both points on the line spanned by the reference pair. -/
theorem recover_secant {a b : K} {P Q : ι → K} (ha : a ≠ 0) (hb : b ≠ 0)
    {i j : ι} (hd : P i * Q j - P j * Q i ≠ 0)
    {c d k : K} {R S : ι → K}
    (e : ∀ u v, functional a b P Q u v = k * functional c d R S u v) :
    (∃ s t : K, ∀ u, P u = s * R u + t * S u) ∧
    (∃ s t : K, ∀ u, Q u = s * R u + t * S u) := by
  let D := P i * Q j - P j * Q i
  have aux (u : ι) := e u i
  have aux' (u : ι) := e u j
  unfold functional at aux aux'
  change D ≠ 0 at hd
  constructor
  · refine ⟨k * c * (R i * Q j - R j * Q i) / (a*D),
      k * d * (S i * Q j - S j * Q i) / (a*D), ?_⟩
    intro u
    field_simp
    unfold D
    linear_combination Q j * aux u - Q i * aux' u
  · refine ⟨k * c * (R j * P i - R i * P j) / (b*D),
      k * d * (S j * P i - S i * P j) / (b*D), ?_⟩
    intro u
    field_simp
    unfold D
    linear_combination P i * aux' u - P j * aux u

theorem recover_point {a c k : K} {P R : ι → K}
    (ha : a ≠ 0) {i : ι} (hi : P i ≠ 0)
    (e : ∀ u v, a * P u * P v = k * (c * R u * R v)) :
    ∃ s : K, ∀ u, P u = s * R u := by
  refine ⟨k*c*R i / (a * P i), ?_⟩
  intro u
  field_simp
  linear_combination e u i

end
end SidonSextics
