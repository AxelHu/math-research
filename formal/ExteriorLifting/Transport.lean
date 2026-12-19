import ExteriorLifting.Jets

/-! Truncated transport units compose on the common square-zero product.
The formulas only require the indicated products to vanish. -/
namespace ExteriorLifting

variable {R : Type*} [CommRing R]

theorem powers_on {x y w : R} (h : x * w = y * w) (c : ℕ) :
    x^c * w = y^c * w := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', mul_assoc, ih, mul_left_comm, h, ← mul_assoc, ← pow_succ]

theorem compose_on {w v r t e a b z k : R} (c : ℕ)
    (hw : w*w = 0) (hv : (v - b^c*w)*w = 0)
    (ht : t = r - k*v + e) (he : e*w = 0) (hr : r*a*b = z) :
    (t*a)^c * b^c * w = z^c * w := by
  rw [sub_mul, mul_assoc, hw, mul_zero, sub_zero] at hv
  have htw : t*w = r*w := by
    rw [ht, add_mul, sub_mul, mul_assoc, hv, he, mul_zero, sub_zero, add_zero]
  rw [← mul_pow]
  apply powers_on
  calc
    _ = t*w*(a*b) := by ring_nf
    _ = _ := by rw [htw, ← hr]; ring_nf

theorem additive_cocycle {w v u A B C : R}
    (h : B * A * w = C * w) (action : B * (v - A*w) = v - A*w) :
    u - C*w = (v - A*w) + (u - B*v) := by
  rw [← h, ← action, mul_sub, ← mul_assoc]
  ring_nf

theorem corrected_overlap {w v A p q : R}
    (h : v - A*w = p - q) (action : A*p = p) :
    v + q = A*(w+p) := by
  rw [mul_add, action, sub_eq_sub_iff_add_eq_add.mp h, add_comm]

theorem jet_add (A b P d t : R) (j : ℕ) :
    jet (A+P) (b+d) t j = jet A b t j + jet P d t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [jet, ih]
    ring_nf

theorem constant_slope {b q : R} (t : R) (h : q*b = 0) (j : ℕ) :
    jet 0 b (t+q) j = jet 0 b t j := by
  cases j with
  | zero => rfl
  | succ j =>
    have he : (t+q) * b = t*b := by rw [add_mul, h, add_zero]
    rw [jet_positive, jet_positive, zero_mul, zero_mul, mul_assoc, mul_assoc,
      mul_comm b, powers_on he j, mul_comm b]

/-- The new ideal has square zero and kills the old slope. -/
theorem linear_change (A t : R) {p b q : R}
    (pq : p*q = 0) (bq : q*b = 0) (qq : q*q = 0) (j : ℕ) :
    jet (A+p) b (t+q) j = jet A b t j + jet p (A*q) t j := by
  have h (x y r : R) : jet x y r j = x*r^j + jet 0 y r j := by
    have ha := jet_add x 0 0 y r j
    rw [add_zero, zero_add] at ha
    have hh := shift x r 0 (by rw [mul_zero]) j
    rw [mul_zero, add_zero] at hh
    rw [ha, hh]
  rw [h, constant_slope t bq, ← shift (A+p) t q qq, add_mul, pq,
    add_zero, ← zero_add (A*q), jet_add]
  rw [h A b, h A 0]
  have hz := shift (0 : R) t 0 (by rw [mul_zero]) j
  rw [mul_zero, zero_mul] at hz
  rw [hz]
  ring_nf

end ExteriorLifting
