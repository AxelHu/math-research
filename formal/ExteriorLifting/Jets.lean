import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-! The two Veronese charts agree over an arbitrary commutative ring.
No division by the last index or by possible zero divisors is used. -/
namespace ExteriorLifting

variable {R : Type*} [CommRing R]

/-- The constant and linear terms for a monomial. This definition also
handles exponent zero without a negative power. -/
def jet (A b t : R) : ℕ → R
  | 0 => A
  | n+1 => jet A b t n * t + b*t^n

theorem jet_positive (A b t : R) (n : ℕ) :
    jet A b t (n+1) = A*t^(n+1) + ((n : R)+1)*b*t^n := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [jet, ih, Nat.cast_succ, pow_succ t (n+1), pow_succ t n]
    ring

theorem shift (A t a : R) (ha : a*a = 0) (j : ℕ) :
    jet A (A*a) t j = A * (t+a)^j := by
  have h (n : ℕ) : (t+a)^n * a = t^n * a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, add_mul, ha, add_zero, mul_left_comm, ih, pow_succ', mul_assoc]
  induction j with
  | zero => simp [jet]
  | succ j ih =>
    rw [jet, ih, pow_succ, mul_add _ t, h]
    ring

theorem complementary_powers {t u : R} (htu : t * u = 1) {k j c : ℕ}
    (h : k + j = c+1) : t^k * u = t^c * u^j := by
  calc
    _ = t^(k+j) * u^(j+1) := by
      rw [pow_add, pow_succ, mul_assoc, ← mul_assoc (t^j), ← mul_pow, htu, one_pow, one_mul]
    _ = _ := by
      rw [h, pow_succ, pow_succ', mul_assoc, ← mul_assoc t, htu, one_mul]

theorem reciprocal (A b : R) {t u : R} (htu : t*u = 1) {k j c : ℕ}
    (h : k+j = c+2) :
    jet A b t k = jet (jet A b t (c+2)) (-(b*t^c)) u j := by
  induction j generalizing k with
  | zero => rw [Nat.add_zero] at h; rw [h]; rfl
  | succ j ih =>
    rw [jet, ← ih (k := k+1) (by omega), jet]
    have he : t^k * u = t^c * u^j := complementary_powers htu (by omega)
    rw [add_mul, mul_assoc, htu, mul_one, mul_assoc b, he, neg_mul,
      mul_assoc b, add_neg_cancel_right]

end ExteriorLifting
