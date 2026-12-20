import RealMultipliers.Cube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A small lift on each rectangle suffices. The total signal over the
entire cube need not lie in a fixed interval of arguments. -/

noncomputable section
namespace RealMultipliers.Cube
open Finset

theorem small_lift {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : ∃ n : ℤ, x-y = n * (2*Real.pi)) : x = y := by
  obtain ⟨n, he⟩ := h
  have hpos : 0 < 2*Real.pi := by positivity
  have hlarge : 1 < Real.pi := by linarith [Real.two_le_pi]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [abs_le.mp hx, abs_le.mp hy, mul_le_mul_of_nonneg_right hn' hpos.le]
  · subst n; simpa [sub_eq_zero] using he
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith [abs_le.mp hx, abs_le.mp hy, mul_le_mul_of_nonneg_right hn' hpos.le]

variable {τ : Type*} [DecidableEq τ]

def corner (H : (τ → Bool) → (τ → Bool) → ℝ) (i : τ) (x y : τ → Bool) : ℝ :=
  H x (invert i y) + H (invert i x) y - H x y - H (invert i x) (invert i y)

theorem lift_bound {E H : (τ → Bool) → (τ → Bool) → ℝ} {c : τ → ℝ} {B : ℝ}
    (hE : ∀ x y, |E x y| ≤ B) (hs : B ≤ 1/4) (hH : RectangleBound H c)
    (hh : ∀ i x y, x i = false → y i = false → |corner H i x y| ≤ 1)
    (hm : ∀ i x y, x i = false → y i = false →
      ∃ n : ℤ, corner E i x y - corner H i x y = n * (2*Real.pi)) :
    RectangleBound E c := by
  intro i x y hx hy
  have he : |corner E i x y| ≤ 1 := by
    unfold corner
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hE x y), abs_le.mp (hE x (invert i y)),
      abs_le.mp (hE (invert i x) y), abs_le.mp (hE (invert i x) (invert i y))]
  exact (hH i x y hx hy).trans_eq (small_lift he (hh i x y hx hy) (hm i x y hx hy)).symm

theorem uniform_bound [Fintype τ] {E : (τ → Bool) → (τ → Bool) → ℝ} {c : τ → ℝ} {B : ℝ}
    (hE : ∀ x y, |E x y| ≤ B) (h : RectangleBound E c) :
    (∑ i, c i) ≤ 4 * B := by
  have ht : (∑ x, E x (fun i => !(x i))) ≤ ∑ _x : τ → Bool, B :=
    sum_le_sum fun x _ => (abs_le.mp (hE x _)).2
  have hb : (∑ _x : τ → Bool, -B) ≤ ∑ x, E x x :=
    sum_le_sum fun x _ => (abs_le.mp (hE x x)).1
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat] at ht hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^Fintype.card τ)
  linarith [opposite h]

end RealMultipliers.Cube
