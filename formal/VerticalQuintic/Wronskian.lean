import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Alternating contractions in the normal Wronskian step. -/

namespace VerticalQuintic
variable {R I : Type*} [CommRing R] [Fintype I]

theorem normal_minor (P₁ P₂ n₁ n₂ n₃ u₁ u₂ u₃ L₀ L₁ b : R)
    (one : P₁*n₂-P₂*n₁ = b*L₀) (two : P₁*u₂-P₂*u₁=b*L₁) :
    P₁*(n₂*u₃-u₂*n₃)-P₂*(n₁*u₃-u₁*n₃)=b*(L₀*u₃-L₁*n₃) := by
  calc
    _ = (P₁*n₂-P₂*n₁)*u₃-(P₁*u₂-P₂*u₁)*n₃ := by ring
    _ = _ := by rw [one,two]; ring

theorem polar_minor (x y z u v w a b : R) :
    (a*x+b*u)*(y*w-z*v)-(a*y+b*v)*(x*w-z*u)=(a*z+b*w)*(y*u-x*v) := by ring

theorem primitive_cancel {L A : R} (p : I → R)
    (hp : ∃ c : I → R, ∑ i, c i * p i = 1)
    (hd : ∀ i, L ∣ A * p i) : L ∣ A := by
  obtain ⟨c,hc⟩ := hp
  calc
    L ∣ ∑ i, c i * (A*p i) :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hd i) _
    _ = A * ∑ i, c i * p i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = A := by rw [hc,mul_one]

/-- After reduction at a first nonzero order, the two primitive factors
are the entries of the complementary minors and the fourth point powers. -/
theorem compare_factors {J : Type*} [Fintype J] (L K A E : R)
    (b : I → R) (p : J → R) (T : J → R)
    (hb : ∃ c : I → R, ∑ i, c i * b i = 1)
    (hp : ∃ c : J → R, ∑ j, c j * p j = 1)
    (eq : ∀ i j, A^4*E*p j*b i = L*K*b i*T j) :
    L*K ∣ A^4*E := by
  apply primitive_cancel p hp
  intro j
  apply primitive_cancel b hb
  intro i
  rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem numerical_gap (m H h d D : ℤ)
    (lt : m < H) (de : D=m-4*d) :
    4*(h-H)+4*m-6-2*h-4*d < 2*h-2-m+D := by omega

end VerticalQuintic
