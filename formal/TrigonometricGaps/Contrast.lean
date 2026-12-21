import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Moving the missing frequency s to j.  The two first-order fractions
give the same multiplier as the quotient of quadratic polynomials.
Strict improvement in the two outer modes needs no bound on u.
-/

noncomputable section
open Complex

namespace TrigonometricGaps.Exchange

def pole (v : ℝ) : ℂ := (v : ℂ) * I

@[simp] theorem pole_im (v : ℝ) : (pole v).im = v := by simp [pole]
@[simp] theorem pole_re (v : ℝ) : (pole v).re = 0 := by simp [pole]
@[simp] theorem pole_neg (v : ℝ) : pole (-v) = -pole v := by simp [pole]

theorem pole_inj {v w : ℝ} (h : pole v = pole w) : v = w := by
  simpa using congrArg Complex.im h

theorem pole_sq (v : ℝ) : pole v ^ 2 = -((v : ℂ) ^ 2) := by
  simp [pole, mul_pow, I_sq]

def residue (j s : ℝ) : ℂ := ((s : ℂ)^2 - j^2) / (2 * pole j)

def fraction (j : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f z / (z - pole j)

def move (j s : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z + residue j s * (fraction j f z - fraction (-j) f z)

variable {j s L : ℝ} {z : ℂ}

theorem factor_nonzero (h₁ : z ≠ pole j) (h₂ : z ≠ pole (-j)) :
    z^2 + (j : ℂ)^2 ≠ 0 := by
  rw [show z^2 + (j : ℂ)^2 = (z - pole j) * (z - pole (-j)) by
    rw [pole_neg]; linear_combination pole_sq j]
  exact mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)

theorem move_eq (hj : 0 < j) (h₁ : z ≠ pole j) (h₂ : z ≠ pole (-j))
    (s : ℝ) (f : ℂ → ℂ) :
    move j s f z = f z * ((z^2 + (s : ℂ)^2) / (z^2 + (j : ℂ)^2)) := by
  have hn : pole j ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hj.ne') I_ne_zero
  have hp := sub_ne_zero.mpr h₁
  have hm := sub_ne_zero.mpr h₂
  rw [show z^2 + (j : ℂ)^2 = (z - pole j) * (z - pole (-j)) by
    rw [pole_neg]; linear_combination pole_sq j]
  unfold move residue fraction
  field_simp
  rw [pole_neg]
  linear_combination -2 * f z * pole j * pole_sq j

private theorem norm_factor (u t a : ℝ) :
    ‖((u : ℂ) + pole t)^2 + (a : ℂ)^2‖ ^ 2 =
      (u^2 + a^2)^2 + t^2 * (t^2 + 2 * u^2 - 2 * a^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

theorem compare (u t : ℝ) (hj : 0 < j) (hs : j < s) (ht : s < |t|) :
    ‖(((u : ℂ) + pole t)^2 + (s : ℂ)^2) /
      (((u : ℂ) + pole t)^2 + (j : ℂ)^2)‖ <
       (u^2 + s^2) / (u^2 + j^2) := by
  have hs' : 0 < s := hj.trans hs
  have ht' : 0 < |t| := hs'.trans ht
  have h₁ : (u : ℂ) + pole t ≠ pole j := by
    intro h
    have he : t = j := by simpa using congrArg Complex.im h
    rw [he, abs_of_pos hj] at ht
    exact lt_asymm ht hs
  have h₂ : (u : ℂ) + pole t ≠ pole (-j) := by
    intro h
    have he : t = -j := by simpa using congrArg Complex.im h
    rw [he, abs_neg, abs_of_pos hj] at ht
    exact lt_asymm ht hs
  have hjs : j^2 < s^2 := (sq_lt_sq₀ hj.le hs'.le).mpr hs
  have hst : s^2 < t^2 := by simpa using (sq_lt_sq₀ hs'.le ht'.le).mpr ht
  rw [norm_div, div_lt_div_iff₀ (norm_pos_iff.mpr (factor_nonzero h₁ h₂)) (by positivity)]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, norm_factor, norm_factor]
  apply sub_pos.mp
  have he : 0 < t^2 * (s^2-j^2) *
      (2*u^2*t^2 + 6*(u^2)^2 + 2*u^2*(j^2+s^2) +
        j^2*(t^2-s^2) + s^2*(t^2-j^2)) := by
    have h₃ := sub_pos.mpr hjs
    have h₄ := sub_pos.mpr hst
    have h₅ := sub_pos.mpr (hjs.trans hst)
    have h₆ : 0 < t^2 := (sq_pos_of_pos hs').trans hst
    positivity
  convert he using 1
  ring

/-- A real positive central coefficient dominates both outer coefficients.
After at least one exchange, domination is strict. -/
def Dominates (L : ℝ) (f : ℂ → ℂ) (strict : Prop) : Prop :=
  ∀ u : ℝ, ∃ a : ℝ, 0 < a ∧ f u = (a : ℂ) ∧ ∀ t : ℝ, |t| = L →
    ‖f ((u : ℂ) + pole t)‖ ≤ a ∧ (strict → ‖f ((u : ℂ) + pole t)‖ < a)

theorem dominates_one (L : ℝ) : Dominates L (fun _ => 1) False := by
  intro u
  exact ⟨1, by norm_num, by simp, by simp⟩

theorem Dominates.next {f : ℂ → ℂ} {p : Prop}
    (hf : Dominates L f p) (hj : 0 < j) (hs : j < s) (hL : s < L) :
    Dominates L (move j s f) True := by
  intro u
  obtain ⟨a, ha, he, hd⟩ := hf u
  have hs' := hj.trans hs
  refine ⟨a * ((u^2 + s^2) / (u^2 + j^2)), by positivity, ?_, ?_⟩
  · have h₁ : (u : ℂ) ≠ pole j := by
      intro h
      exact hj.ne (by simpa using congrArg Complex.im h)
    have h₂ : (u : ℂ) ≠ pole (-j) := by
      intro h
      have hn : 0 = -j := by simpa using congrArg Complex.im h
      linarith
    rw [move_eq hj h₁ h₂, he]
    push_cast
    rfl
  · intro t ht
    have h₁ : (u : ℂ) + pole t ≠ pole j := by
      intro h
      have h' : t = j := by simpa using congrArg Complex.im h
      rw [h', abs_of_pos hj] at ht
      linarith
    have h₂ : (u : ℂ) + pole t ≠ pole (-j) := by
      intro h
      have h' : t = -j := by simpa using congrArg Complex.im h
      rw [h', abs_neg, abs_of_pos hj] at ht
      linarith
    rw [move_eq hj h₁ h₂, norm_mul]
    have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hd t ht).1
      (compare u t hj hs (ht ▸ hL)) (norm_nonneg _) ha
    exact ⟨h.le, fun _ => h⟩

end TrigonometricGaps.Exchange
