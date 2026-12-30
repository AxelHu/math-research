module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Uniform complex averages and directional Cauchy--Schwarz

All expectations are uniform. The shift inequality only requires an
additive family of translations leaving one factor unchanged.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X Y : Type*}

/-- The closed complex unit disk constraint on a test. -/
def Bounded (f : X → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

lemma Bounded.mul {f g : X → ℂ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x * g x) := by
  intro x
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hg x)

lemma Bounded.conj {f : X → ℂ} (hf : Bounded f) :
    Bounded (fun x => conj (f x)) := by
  intro x
  simpa using hf x

lemma Bounded.comp {f : X → ℂ} (hf : Bounded f) (p : Y → X) : Bounded (f ∘ p) :=
  fun y => hf (p y)

section Finite
variable [Fintype X] [Fintype Y]

lemma mean_conj (f : X → ℂ) : conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, Complex.conj_natCast]

lemma mean_re (f : X → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
    div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum]

lemma mean_prod (f : X × Y → ℂ) : (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x, y) := by
  simpa only [univ_product_univ] using expect_product univ univ f

lemma norm_mean_le (f : X → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

lemma Bounded.mean [Nonempty X] {f : X → ℂ} (hf : Bounded f) : ‖𝔼 x, f x‖ ≤ 1 :=
  (norm_mean_le f).trans (expect_le univ_nonempty (fun x _ => hf x))

lemma norm_mean_sq [Nonempty X] (f : X → ℂ) :
    ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mean_le f) 2).trans ?_
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun _ => (1 : ℝ))

lemma mul_mean_sq [Nonempty X] {f : X → ℂ} (hf : Bounded f) (g : X → ℂ) :
    ‖𝔼 x, f x * g x‖ ^ 2 ≤ 𝔼 x, ‖g x‖ ^ 2 := by
  refine (norm_mean_sq _).trans (expect_le_expect (fun x _ => ?_))
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf x)) 2

lemma re_mean_sq [Nonempty X] (f : X → ℂ) :
    (𝔼 x, f x).re ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans (norm_mean_sq f)

lemma norm_mean_sq_eq (f : X → ℂ) :
    ‖𝔼 x, f x‖ ^ 2 = (𝔼 x, 𝔼 y, f x * conj (f y)).re := by
  rw [← Fintype.expect_mul_expect, ← mean_conj, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end Finite

section Shifts
variable [AddCommGroup X] [AddCommGroup Y]

/-- Multiplicative difference, defined also for non-unit disk tests. -/
def diff (a : X) (f : X → ℂ) (x : X) : ℂ := f (x + a) * conj (f x)

lemma Bounded.diff {f : X → ℂ} (hf : Bounded f) (a : X) : Bounded (diff a f) :=
  (hf.comp (fun x => x + a)).mul hf.conj

lemma diff_mul (a : X) (f g : X → ℂ) :
    diff a (fun x => f x * g x) = fun x => diff a f x * diff a g x := by
  funext x
  simp only [diff, map_mul]
  ring

lemma diff_comp (p : X →+ Y) (a : X) (f : Y → ℂ) :
    diff a (f ∘ p) = diff (p a) f ∘ p := by
  funext x
  simp only [diff, Function.comp_apply, map_add]

variable [Fintype X] [Fintype Y]

lemma mean_shift (f : X → ℂ) (a : X) : (𝔼 x, f (x + a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

/-- A squared average along a translated subgroup is the corresponding
average of first differences. -/
lemma shift_square (p : Y →+ X) (g : X → ℂ) :
    (𝔼 x, ‖𝔼 h, g (x + p h)‖ ^ 2) = (𝔼 h, 𝔼 x, diff (p h) g x).re := by
  simp_rw [norm_mean_sq_eq, ← mean_re]
  congr 1
  calc
    _ = 𝔼 x, 𝔼 k, 𝔼 h, diff (p h) g (x + p k) := by
      refine expect_congr rfl (fun x _ => ?_)
      rw [expect_comm]
      refine expect_congr rfl (fun k _ => ?_)
      rw [← mean_shift (fun h => g (x + p h) * conj (g (x + p k))) k]
      simp only [diff, map_add, add_comm (p _ : X) (p k), add_assoc]
    _ = 𝔼 h, 𝔼 x, diff (p h) g x := by
      rw [expect_comm]
      conv_rhs => rw [← Fintype.expect_const (ι := Y) (𝔼 h, 𝔼 x, diff (p h) g x)]
      refine expect_congr rfl (fun k _ => ?_)
      rw [expect_comm]
      exact expect_congr rfl (fun h _ => mean_shift (diff (p h) g) (p k))

/-- A directional van der Corput inequality with an invariant weight. -/
lemma shift_bound (p : Y →+ X) {f : X → ℂ} (hf : Bounded f)
    (hi : ∀ x h, f (x + p h) = f x) (g : X → ℂ) :
    ‖𝔼 x, f x * g x‖ ^ 2 ≤ (𝔼 h, 𝔼 x, diff (p h) g x).re := by
  have hm : (𝔼 x, f x * g x) = 𝔼 x, f x * 𝔼 h, g (x + p h) := by
    simp_rw [mul_expect]
    rw [expect_comm]
    conv_lhs => rw [← Fintype.expect_const (ι := Y) (𝔼 x, f x * g x)]
    refine expect_congr rfl (fun h _ => ?_)
    simpa only [hi] using (mean_shift (fun x => f x * g x) (p h)).symm
  rw [hm, ← shift_square]
  exact mul_mean_sq hf _

end Shifts
end
end FourAnalysis
