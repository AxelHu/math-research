import PrimeEntropy.Tail.Cap
import PrimeEntropy.Shift.Orbits

/-!
# Combining the tail prices

The tail-tail product and the outside entropy must share the same
mixing gain. A fraction of the latter pays for possible returns to the
identity. The remaining fraction can use a sharper entropy bound.
-/

noncomputable section

open Finset Real

namespace PrimeEntropy.Tail

variable {α β : Type*} [Fintype α] [Fintype β] {T U : α → ℝ} {a b : ℝ}

/-- The cheaper price at the identity can be used on half the tail product
if a sufficient multiple of the mixing gain is set aside. -/
theorem return_cost {σ : α → α} {price cheap γ : ℝ}
    (hT : ∀ i, 0 ≤ T i) (hU : ∀ i, 0 ≤ U i)
    (ha : 0 < a) (hb : 0 < b) (hσ : Function.Involutive σ) (hfix : ∀ i, σ i ≠ i)
    (hprice : cheap ≤ price)
    (hγ : (price-cheap) * (b * (∑ i, T i) + a * (∑ i, U i)) / (4*a*b) ≤ γ) :
    (price+cheap) / 2 * (∑ i, T i) * (∑ i, U i) - γ * J a b T U ≤
      price * (∑ i, T i) * (∑ i, U i) - (price-cheap) * (∑ i, T i * U (σ i)) := by
  have h := mul_le_mul_of_nonneg_left (collision_le hT hU ha hb hσ hfix)
    (sub_nonneg.mpr hprice)
  have hc := mul_le_mul_of_nonneg_right hγ (J_nonneg hT hU ha hb)
  rw [div_mul_eq_mul_div] at hc
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc,
    ← mul_assoc (price-cheap) _ (J a b T U)] at h
  linarith only [h,hc]

/-- Simultaneous lower bound for the outside entropy and the tail product
cost. The input and output alphabets can differ. -/
theorem allocate {W D R r d : β → ℝ} {m cost expected γ basic refined : ℝ}
    (hW : ∀ i, 0 ≤ W i) (hD : ∀ i, 0 ≤ D i) (hR : ∀ i, W i + D i ≤ R i)
    (hm : 0 ≤ m) (hM : m ≤ ∑ i, W i) (hr : ∀ i, W i ≤ r i) (hd : ∀ i, D i ≤ d i)
    (hcost : expected - γ * J a b T U ≤ cost)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hbasic : basic + J a b T U ≤ Φ W) (hrefined : refined ≤ Φ W) :
    expected + γ * basic + (1-γ) * refined +
      (∑ i, marginal m (r i) (d i) * D i) ≤ cost + Φ R := by
  have he := (Φ_add_lower hW hD hm hM hr hd).trans
    (Φ_mono (fun i => add_nonneg (hW i) (hD i)) hR)
  linarith only [he, hcost, mul_le_mul_of_nonneg_left hbasic h₀,
    mul_le_mul_of_nonneg_left hrefined (sub_nonneg.mpr h₁)]

/-- The bilinear remainder after linearization at arbitrary centers.
Absolute values allow arbitrary signs in the price matrix. -/
theorem centered_term {z p q u v x y : ℝ}
    (hx : |p-u| ≤ x) (hy : |q-v| ≤ y) :
    z*v*p + z*u*q - z*u*v - |z| * x * y ≤ z*p*q := by
  have he : |z*(p-u)*(q-v)| ≤ |z| * x * y := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hx))
  linarith only [(abs_le.mp he).1]

/-- Every positive entropy tangent can be used, independently of how
the point was selected. -/
theorem cost_tangent {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    (1+log z)*x-z ≤ -negMulLog x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, negMulLog_zero, mul_zero]
    linarith
  have ht := log_le_sub_one_of_pos (div_pos hz h)
  rw [log_div hz.ne' h.ne', le_sub_iff_add_le, le_div_iff₀ h] at ht
  rw [negMulLog_def]
  linarith only [ht]

end PrimeEntropy.Tail
