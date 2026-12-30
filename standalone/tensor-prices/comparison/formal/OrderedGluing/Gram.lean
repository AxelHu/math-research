module

public import OrderedGluing.SixSampler

@[expose] public section

/-!
# The three row inner products

After a cyclic shift, an off-diagonal inner product consists of
two copies of z and one copy of z^(-2). Its modulus detects z^3.
-/

noncomputable section
open scoped ComplexConjugate

namespace OrderedPhases.Power.Six

def symbol (z : Circle) (x : F) := (↑(z^x.val) : ℂ)

def ternary (z : Circle) (x t u : F) := symbol z (x + (t + u))

theorem uniform_sum (f : F → ℂ) : average uniform f = (f 0 + f 1 + f 2) / 3 := by
  have he : (Finset.univ : Finset F) = {0, 1, 2} := by decide
  rw [average, he, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [uniform]
  push_cast
  ring

theorem rotate (z : Circle) (x u : F) :
    gram uniform (ternary z x) (u+1) u =
      average uniform (fun t => symbol z (t+1) * conj (symbol z t)) := by
  unfold gram average ternary
  refine Fintype.sum_equiv (Equiv.addLeft (x+u)) _ _ ?_
  intro t
  change (↑((1:ℝ)/3) : ℂ) * _ = (↑((1:ℝ)/3) : ℂ) *
    (symbol z (x+u+t+1) * conj (symbol z (x+u+t)))
  dsimp only
  rw [show x+(t+(u+1)) = x+u+t+1 by ring, show x+(t+u) = x+u+t by ring]

theorem rotate_value (z : Circle) (x u : F) :
    3 * gram uniform (ternary z x) (u+1) u * (↑(z^2) : ℂ) =
      2 * (↑(z^3) : ℂ) + 1 := by
  rw [rotate, uniform_sum]
  have h (a b : Circle) : (a : ℂ) * conj (b : ℂ) = (↑(a * b⁻¹) : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  have h₁ : z^2 * z⁻¹ = z := by rw [pow_two, mul_inv_cancel_right]
  have h₀ : symbol z 0 = (↑(1 : Circle) : ℂ) := by
    simp only [symbol, ZMod.val_zero, pow_zero]
  have hz : symbol z 1 = (z : ℂ) := by
    rw [symbol, show (1:F).val = 1 by rfl, pow_one]
  have ht : symbol z 2 = (↑(z^2) : ℂ) := by
    rw [symbol, show (2:F).val = 2 by rfl]
  simp only [zero_add, show (1:F)+1 = 2 by decide, show (2:F)+1 = 0 by decide,
    h₀, hz, ht, h, h₁, inv_one, mul_one, one_mul]
  rw [mul_div_cancel₀ _ (by norm_num), add_mul, add_mul,
    ← Circle.coe_mul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, ← pow_succ']
  ring

theorem off_diag (z : Circle) (x u : F) :
    ‖gram uniform (ternary z x) (u+1) u‖ ≤ 1 - chord (z^3)^2 / 9 := by
  have hv : ∀ w : Circle, ‖2*(w : ℂ) + 1‖^2 = 9 - 2 * chord w ^ 2 := by
    intro w
    have hw : Complex.normSq (w : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [chord_eq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply] at hw ⊢
    linarith
  have he := hv (z^3)
  rw [← rotate_value z x u, norm_mul, Circle.norm_coe, mul_one, norm_mul] at he
  norm_num at he
  nlinarith [sq_nonneg (‖gram uniform (ternary z x) (u+1) u‖ - 1)]

end OrderedPhases.Power.Six
