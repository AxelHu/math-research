module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A rational Gaussian moment and its conjugate differ on every power

The proof only uses that the two traces of an integral Gaussian rational
are rational integers. In the open first quadrant the traces of a root
of unity would both be one, contradicting the equation of the circle.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Complex
open scoped ComplexConjugate

private theorem trace_one {r : ℚ} (hi : IsIntegral ℤ (r : ℂ))
    (h₀ : 0 < r) (h₂ : r < 2) : r = 1 := by
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_ratCast_iff.mp hi)
  change (a : ℚ) = r at ha
  subst r
  have h₁ : 0 < a := by exact_mod_cast h₀
  have h₃ : a < 2 := by exact_mod_cast h₂
  rw [show a = 1 by omega]
  norm_num

private theorem integral_of_power {w : ℂ} {n : ℕ} (hn : 0 < n)
    (hw : w ^ n = 1) : IsIntegral ℤ w :=
  IsIntegral.of_pow hn (hw.symm ▸ isIntegral_one)

/-- No rational point in the open first quadrant of the unit circle
is torsion. We spell out the two rational coordinates. -/
theorem rational_quadrant {w : ℂ} {r t : ℚ}
    (hr : w.re = r) (ht : w.im = t) (h₀ : 0 < r) (h₁ : 0 < t)
    (hc : r ^ 2 + t ^ 2 = 1) {n : ℕ} (hn : 0 < n) : w ^ n ≠ 1 := by
  intro hw
  have hi := integral_of_power hn hw
  have hj := integral_of_power hn (show (conj w) ^ n = 1 by rw [← map_pow, hw, map_one])
  have hI := integral_of_power (by decide : 0 < 4) I_pow_four
  have hreal : IsIntegral ℤ ((↑(2 * r : ℚ)) : ℂ) := by
    have h := hi.add hj
    rw [add_conj, hr] at h
    push_cast at h ⊢
    exact h
  have himag : IsIntegral ℤ ((↑(2 * t : ℚ)) : ℂ) := by
    have h := (hi.sub hj).mul hI.neg
    rw [sub_conj, ht, mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one] at h
    push_cast at h ⊢
    exact h
  have hr' := trace_one hreal (by linarith) (by nlinarith [sq_pos_of_pos h₁])
  have ht' := trace_one himag (by linarith) (by nlinarith [sq_pos_of_pos h₀])
  nlinarith

/-- A Gaussian rational in the open sector between 1 and 1+i has
a nontorsion ratio to its complex conjugate. -/
theorem ratio_nontorsion {z : ℂ} {a b : ℚ} (ha : z.re = a) (hb : z.im = b)
    (h₀ : 0 < b) (h₁ : b < a) {n : ℕ} (hn : 0 < n) :
    (z / conj z) ^ n ≠ 1 := by
  let d := a * a + b * b
  have hd : 0 < d := by unfold d; nlinarith
  apply rational_quadrant (r := (a * a - b * b) / d) (t := (2 * a * b) / d)
    _ _ _ _ _ hn
  · rw [div_re, normSq_apply, conj_re, conj_im, ha, hb]
    unfold d
    push_cast
    ring
  · rw [div_im, normSq_apply, conj_re, conj_im, ha, hb]
    unfold d
    push_cast
    ring
  · exact div_pos (by nlinarith) hd
  · exact div_pos (mul_pos (mul_pos (by norm_num) (h₀.trans h₁)) h₀) hd
  · field_simp
    unfold d
    ring

/-- Strict separation at every positive grouped power. -/
theorem powers_ne {z : ℂ} {a b : ℚ} (ha : z.re = a) (hb : z.im = b)
    (h₀ : 0 < b) (h₁ : b < a) {n : ℕ} (hn : 0 < n) :
    z ^ n ≠ (conj z) ^ n := by
  intro he
  have hz : z ≠ 0 := by
    intro h
    have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast h₀
    rw [h, zero_im] at hb
    exact this.ne hb
  apply ratio_nontorsion ha hb h₀ h₁ hn
  rw [div_pow, ← he, div_self (pow_ne_zero n hz)]

end PhasePrices.Imaginary
