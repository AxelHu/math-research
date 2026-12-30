module

public import PriceReg.Fekete

/-!
# Compatibility with multiplication, contractions and scaling

The relations on the model need only be closed under multiplication by
a common factor. We replace one copy at a time, keeping the product of
all remaining factors as a parameter of the induction.
-/

@[expose] public section

noncomputable section

namespace PhasePrices.Gauge

variable {T : Type*} [CommMonoid T] {S : Model T} {f : T → ℝ} (h : Gauge S f)
include h

theorem regularization_sub (x y : T) :
    regularization f (x * y) ≤ regularization f x + regularization f y := by
  refine le_of_tendsto_of_tendsto' (h.regularization_tendsto (x * y))
    ((h.regularization_tendsto x).add (h.regularization_tendsto y)) fun n => ?_
  rw [mul_pow,← add_div]
  exact div_le_div_of_nonneg_right (h.sub _ _) (Nat.cast_nonneg n)

theorem regularization_stable : Stable (regularization f) := by
  intro x n
  apply le_antisymm
  · induction n with
    | zero => rw [pow_zero,h.regularization_unit,Nat.cast_zero,zero_mul]
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact (h.regularization_sub _ _).trans (add_le_add_left ih _)
  apply le_regularization
  intro k
  rw [← pow_mul,mul_left_comm,← mul_assoc,← Nat.cast_mul]
  exact h.regularization_mem x (n * k)

theorem step_power {x y : T} (hs : S.step x y) (a : T) (n : ℕ) :
    f (a * y ^ n) ≤ f (a * x ^ n) := by
  induction n generalizing a with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    have he := h.mono (S.step_mul (a * y ^ n) hs)
    rw [mul_right_comm a (y ^ n) x] at he
    rw [mul_right_comm a (x ^ n) x]
    exact he.trans (ih (a * x))

theorem regularization_mono {x y : T} (hs : S.step x y) :
    regularization f y ≤ regularization f x := by
  apply le_regularization
  intro n
  refine (h.regularization_mem y n).trans ?_
  simpa only [one_mul] using h.step_power hs 1 n

theorem scale_power (r : ℝ) (x a : T) (n : ℕ) :
    f (a * (S.scale r x) ^ n) = n * r + f (a * x ^ n) := by
  induction n generalizing a with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul,zero_add]
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc,← S.scale_mul,h.scale,
      mul_right_comm a ((S.scale r x) ^ n) x,ih,
      mul_right_comm a x (x ^ n),Nat.cast_succ]
    ring

theorem regularization_scale (r : ℝ) (x : T) :
    regularization f (S.scale r x) = r + regularization f x := by
  have he (n : ℕ) : f ((S.scale r x) ^ n) = n * r + f (x ^ n) := by
    simpa only [one_mul] using h.scale_power r x 1 n
  apply le_antisymm
  · rw [← sub_le_iff_le_add']
    apply le_regularization
    intro n
    have hb := h.regularization_mem (S.scale r x) n
    rw [he] at hb
    rw [mul_sub,sub_le_iff_le_add']
    exact hb
  apply le_regularization
  intro n
  rw [he,mul_add]
  exact add_le_add_right (h.regularization_mem x n) _

end PhasePrices.Gauge
