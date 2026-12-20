import SpectralThresholds.Orbit
import Mathlib.Algebra.BigOperators.Fin

/-! Independent rounding on two axes. The three possible symbols on each
axis, in order, mean zero, plus two and minus two. -/

noncomputable section
namespace SpectralThresholds
open Finset

abbrev Digit := Fin 3
abbrev SymbolPair := Digit × Digit

def digitValue : Digit → ℝ := ![0, 2, -2]

def digitMass (a : ℝ) : Digit → ℝ :=
  ![1 - |a| / 2, (|a| + a) / 4, (|a| - a) / 4]

lemma digit_nonneg {a : ℝ} (h : |a| ≤ 2) (i : Digit) : 0 ≤ digitMass a i := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · change 0 ≤ 1 - |a| / 2
    linarith
  · change 0 ≤ (|a| + a) / 4
    linarith only [neg_le_abs a]
  · change 0 ≤ (|a| - a) / 4
    linarith only [le_abs_self a]

lemma digit_total (a : ℝ) : ∑ i, digitMass a i = 1 := by
  simp [Fin.sum_univ_succ, digitMass]
  ring

lemma digit_mean (a : ℝ) : ∑ i, digitMass a i * digitValue i = a := by
  simp [Fin.sum_univ_succ, digitMass, digitValue]
  ring

lemma digit_error (a b : ℝ) :
    ∑ i, digitMass a i * (digitValue i-b)^2 = (a-b)^2 + (2*|a| - a^2) := by
  simp [Fin.sum_univ_succ, digitMass, digitValue]
  ring

def symbolMass (z : ℂ) (s : SymbolPair) : ℝ := digitMass z.re s.1 * digitMass z.im s.2

def symbolValue (s : SymbolPair) : ℂ := ⟨digitValue s.1, digitValue s.2⟩

lemma symbol_nonneg {z : ℂ} (h : ‖z‖ ≤ 2) (s : SymbolPair) : 0 ≤ symbolMass z s :=
  mul_nonneg (digit_nonneg ((Complex.abs_re_le_norm z).trans h) s.1)
    (digit_nonneg ((Complex.abs_im_le_norm z).trans h) s.2)

lemma symbol_total (z : ℂ) : ∑ s, symbolMass z s = 1 := by
  simp only [Fintype.sum_prod_type, symbolMass, ← mul_sum, digit_total, mul_one]

lemma symbol_axes (z : ℂ) (f g : Digit → ℝ) :
    ∑ s, symbolMass z s * (f s.1 + g s.2) =
      (∑ i, digitMass z.re i * f i) + ∑ i, digitMass z.im i * g i := by
  have ha (i j) : symbolMass z (i,j) * (f i + g j) =
      (digitMass z.re i * f i) * digitMass z.im j +
      digitMass z.re i * (digitMass z.im j * g j) := by
    unfold symbolMass
    ring
  rw [Fintype.sum_prod_type]
  simp only [ha, sum_add_distrib, ← mul_sum, ← sum_mul, digit_total, mul_one, one_mul]

end SpectralThresholds
