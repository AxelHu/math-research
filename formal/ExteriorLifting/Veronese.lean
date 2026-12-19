import ExteriorLifting.Transport

/-! First variations of the full binary Veronese column. -/
namespace ExteriorLifting

variable {R : Type*} [CommRing R]

/-- Differential of the monomial X^k Y^j in the direction (a,b). -/
def polar (x y a b : R) (k j : ℕ) : R :=
  jet 0 a x k * y^j + x^k * jet 0 b y j

theorem affine_differential (x t a b : R) (k j : ℕ) :
    polar x (x*t) a b k j =
      jet (((k+j : ℕ) : R) * x^(k+j-1) * a) (x^(k+j-1)*(b-t*a)) t j := by
  cases k <;> cases j <;>
    simp only [polar, jet_positive, Nat.zero_add, Nat.add_zero, Nat.add_succ, Nat.succ_add,
      Nat.succ_sub_one, Nat.cast_zero, Nat.cast_add, Nat.cast_succ,
      pow_add, mul_pow, pow_succ, pow_zero, jet.eq_1] <;> ring

/-- The determinant condition on the tuple variation leaves precisely
the slope in the corresponding affine chart. -/
theorem chart_differential (x t a b g q W : R) {k j c : ℕ} (h : k+j = c+2)
    (det : x*b - (x*t)*a = g*x^2*q + W) :
    polar x (x*t) a b k j =
      jet (((c+2 : ℕ) : R)*x^(c+1)*a) (g*x^(c+2)*q + x^c*W) t j := by
  have he : x^(c+1) * (b-t*a) = g*x^(c+2)*q + x^c*W := by
    calc
      _ = x^c * (x*b - (x*t)*a) := by rw [pow_succ]; ring
      _ = _ := by rw [det, pow_add]; ring
  rw [affine_differential, h, show c+2-1 = c+1 by omega, he]

theorem tuple_correction (x t a b g q : R) {k j c : ℕ} (h : k+j = c+2)
    (det : x*b - (x*t)*a = g*x^2*q)
    (B : R) (pq : (((c+2 : ℕ) : R)*x^(c+1)*a)*q = 0) (bq : q*B = 0) (qq : q*q = 0) :
    jet (g*x^(c+2) + ((c+2 : ℕ) : R)*x^(c+1)*a) B (t+q) j =
      jet (g*x^(c+2)) B t j + polar x (x*t) a b k j := by
  rw [linear_change _ _ pq bq qq, chart_differential x t a b g q 0 h (by rw [det, add_zero]),
    mul_zero, add_zero]

end ExteriorLifting
