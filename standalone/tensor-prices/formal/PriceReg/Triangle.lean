module

public import PriceReg.Compatibility

/-!
# The triangle inequality survives regularization

We expand one factor at a time. At depth n the induction statement keeps
arbitrary powers of x and y as extra factors. Every use of the triangle
inequality is therefore a translate of the original relation x + y = z.
No partial sum of a binomial expansion needs to be a nonzero tensor.
-/

@[expose] public section

noncomputable section

namespace PhasePrices.Gauge

open Real

variable {T : Type*} [CommMonoid T] {S : Model T} {f : T → ℝ}

theorem combine_branches {p q r : ℝ} (hr : exp r = exp p + exp q)
    (C : ℝ) (a b n : ℕ) :
    exp (C + ((a+1 : ℕ) : ℝ) * p + b * q + n * r) +
      exp (C + a * p + ((b+1 : ℕ) : ℝ) * q + n * r) =
      exp (C + a * p + b * q + ((n+1 : ℕ) : ℝ) * r) := by
  let L := C + a * p + b * q + n * r
  have hx : C + ((a+1 : ℕ) : ℝ) * p + b * q + n * r = L + p := by
    unfold L
    rw [Nat.cast_add,Nat.cast_one]
    ring
  have hy : C + a * p + ((b+1 : ℕ) : ℝ) * q + n * r = L + q := by
    unfold L
    rw [Nat.cast_add,Nat.cast_one]
    ring
  have hz : C + a * p + b * q + ((n+1 : ℕ) : ℝ) * r = L + r := by
    unfold L
    rw [Nat.cast_add,Nat.cast_one]
    ring
  rw [hx,hy,hz,exp_add L p,exp_add L q,exp_add L r,hr,mul_add]

variable (h : Gauge S f)
include h

/-- A mixed-product estimate, uniform in both outside exponents.
The constants in the two affine bounds are paid only once. -/
theorem mixed_bound {x y z : T} (hs : S.sum x y z) {p q r A B : ℝ}
    (hx : ∀ a : ℕ, f (x ^ a) ≤ A + a * p)
    (hy : ∀ b : ℕ, f (y ^ b) ≤ B + b * q)
    (hr : exp r = exp p + exp q) (a b n : ℕ) :
    f (x ^ a * y ^ b * z ^ n) ≤ A + B + a * p + b * q + n * r := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
    linarith only [h.sub (x ^ a) (y ^ b),hx a,hy b]
  | succ n ih =>
    apply exp_le_exp.mp
    have he := h.tri (S.sum_mul (x ^ a * y ^ b * z ^ n) hs)
    have ex : x ^ a * y ^ b * z ^ n * x = x ^ (a + 1) * y ^ b * z ^ n := by
      rw [pow_succ,mul_right_comm (x ^ a * y ^ b) (z ^ n) x,mul_right_comm (x ^ a) (y ^ b) x]
    have ey : x ^ a * y ^ b * z ^ n * y = x ^ a * y ^ (b + 1) * z ^ n := by
      rw [pow_succ,mul_right_comm (x ^ a * y ^ b) (z ^ n) y,mul_assoc (x ^ a) (y ^ b) y]
    rw [ex,ey,mul_assoc (x ^ a * y ^ b) (z ^ n) z,← pow_succ] at he
    refine he.trans ?_
    rw [← combine_branches hr (A+B) a b n]
    exact add_le_add (exp_le_exp.mpr (ih (a+1) b)) (exp_le_exp.mpr (ih a (b+1)))

/-- The common positive slack on the two input slopes increases the
output logarithmic slope by exactly that same amount. -/
theorem regularization_tri {x y z : T} (hs : S.sum x y z) :
    exp (regularization f z) ≤ exp (regularization f x) + exp (regularization f y) := by
  have hp : 0 < exp (regularization f x) + exp (regularization f y) :=
    add_pos (exp_pos _) (exp_pos _)
  apply (le_log_iff_exp_le hp).mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A,hA⟩ := h.affine_bound x (lt_add_of_pos_right _ hε)
  obtain ⟨B,hB⟩ := h.affine_bound y (lt_add_of_pos_right _ hε)
  let r := log (exp (regularization f x) + exp (regularization f y)) + ε
  have hr : exp r = exp (regularization f x + ε) + exp (regularization f y + ε) := by
    unfold r
    rw [exp_add,exp_log hp,exp_add,exp_add,add_mul]
  apply h.regularization_le_of_affine (C := A+B)
  intro n
  simpa only [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] using
    h.mixed_bound hs hA hB hr 0 0 n

end PhasePrices.Gauge
