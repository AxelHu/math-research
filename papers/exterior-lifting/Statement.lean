import ExteriorLifting

open ExteriorLifting ExteriorAlgebra PowerSeries

section Exterior

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (B : Rows R M)

example (n : ℕ) (x : ExteriorAlgebra R M) (hx : x ∈ part R M (2*n+2)) :
    B.F * B.G * x = 0 ↔
    ∃ p ∈ part R M (2*n+1), ∃ q ∈ part R M (2*n+1), x = p*B.G + B.F*q :=
  (B.variation_exact n).1 x hx

example (n : ℕ) {p q : ExteriorAlgebra R M}
    (hp : p ∈ part R M (2*n+1)) (hq : q ∈ part R M (2*n+1)) :
    p * B.G + B.F * q = 0 ↔
    ∃ a ∈ part R M (2*n), ∃ b ∈ part R M (2*n), ∃ c ∈ part R M (2*n),
      p = a*B.F + b*B.G ∧ q = c*B.F - a*B.G :=
  (B.variation_exact n).2 p hp q hq

example (half : ∃ b : R, b+b = 1) (w : Series R M)
    (hw : ∀ n, coeff n w ∈ part R M (2*n+2)) (start : coeff 0 w = B.F * B.G) :
    w*w = 0 ↔ ∃ x y : Series R M, GradedSeries 1 x ∧ GradedSeries 1 y ∧
      coeff 0 x = B.F ∧ coeff 0 y = B.G ∧ w = x*y := by
  constructor
  · intro sq
    exact Approximation.factorization half (B := B) (w := w) ⟨hw, start, sq⟩
  rintro ⟨x, y, hx, hy, _, _, rfl⟩
  exact hx.product_zero hy half

end Exterior

section Charts

variable {R : Type*} [CommRing R]

example (A b t u : R) (htu : t*u = 1) (k j c : ℕ) (h : k+j = c+2) :
    jet A b t k = jet (jet A b t (c+2)) (-(b*t^c)) u j :=
  reciprocal A b htu h

example (w v u r t e a b z k : R) (c : ℕ)
    (hw : w*w = 0) (hv : (v-b^c*w)*w = 0)
    (ht : t = r - k*v + e) (he : e*w = 0) (hr : r*a*b = z)
    (action : (t*a)^c * (v-b^c*w) = v-b^c*w) :
    u - z^c*w = (v - b^c*w) + (u - (t*a)^c*v) :=
  additive_cocycle (compose_on c hw hv ht he hr) action

example (x t a b g q W : R) {k j c : ℕ} (h : k+j = c+2)
    (det : x*b - (x*t)*a = g*x^2*q + W) :
    polar x (x*t) a b k j =
      jet (((c+2 : ℕ) : R)*x^(c+1)*a) (g*x^(c+2)*q + x^c*W) t j :=
  chart_differential x t a b g q W h det

end Charts
