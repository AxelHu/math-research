import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Real lifts of near-zero characters

Use the principal argument divided by one turn. Chord distance bounds
circle distance with factor four. On a difference set in a sufficiently
short arc, the relations 2d = x + e with x in D+D lift without a carry.
-/

noncomputable section

open Finset Real
open scoped Pointwise

namespace EntropySubgroups.Spectrum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Representative in turns, with absolute value at most one half. -/
def turn (ψ : AddChar G ℂ) (x : G) : ℝ := (ψ x).arg / (2 * π)

private theorem unit_exp (ψ : AddChar G ℂ) (x : G) :
    Complex.exp (((ψ x).arg : ℂ) * Complex.I) = ψ x := by
  simpa only [ψ.norm_apply, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (ψ x)

private theorem phase (ψ : AddChar G ℂ) (x : G) :
    ((AddCircle.toCircle (turn ψ x : AddCircle (1 : ℝ))) : ℂ) = ψ x := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, turn,
    mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  exact unit_exp ψ x

/-- Write a complex character additively in turns. -/
def circleChar (ψ : AddChar G ℂ) : G →+ AddCircle (1 : ℝ) where
  toFun x := turn ψ x
  map_zero' := by simp [turn]
  map_add' x y := by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.coe_injective
    rw [AddCircle.toCircle_add, Circle.coe_mul, phase, phase, phase, ψ.map_add_eq_mul]

theorem circleChar_eq_zero (ψ : AddChar G ℂ) {x : G} (h : circleChar ψ x = 0) :
    ψ x = 1 := by
  change (turn ψ x : AddCircle (1 : ℝ)) = 0 at h
  rw [← phase ψ x, h, AddCircle.toCircle_zero, Circle.coe_one]

theorem norm_circleChar (ψ : AddChar G ℂ) (x : G) :
    ‖circleChar ψ x‖ = |turn ψ x| := by
  apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
  rw [turn, abs_div, abs_of_pos (by positivity : 0 < 2*π), abs_one]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [Complex.abs_arg_le_pi (ψ x)]

theorem turn_chord_bound (ψ : AddChar G ℂ) (x : G) :
    4 * |turn ψ x| ≤ ‖ψ x - 1‖ := by
  have h := mul_abs_le_abs_sin (x := (ψ x).arg / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num))
  have he := Complex.norm_exp_I_mul_ofReal_sub_one (ψ x).arg
  rw [mul_comm Complex.I, unit_exp, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  rw [he, turn, abs_div, abs_of_pos (by positivity : 0 < 2*π)]
  calc
    _ = 2 * (2 / π * |(ψ x).arg / 2|) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

variable [DecidableEq G]

private theorem short_pair {a b : ℝ} (ha : |a| ≤ 1/4) (hb : |b| ≤ 1/8) :
    a+b ∈ Set.Ico (-(1:ℝ)/2) (-(1:ℝ)/2 + 1) := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  constructor <;> linarith

theorem turn_double {D : Finset G} (ψ : AddChar G ℂ)
    (hs : ∀ u ∈ D, |turn ψ u| ≤ 1/8)
    {d e x : G} (hd : d ∈ D) (he : e ∈ D) (hx : x ∈ D+D) (h : d+d = x+e) :
    turn ψ d + turn ψ d = turn ψ x + turn ψ e := by
  have hx' : |turn ψ x| ≤ 1/4 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [← norm_circleChar, map_add]
    apply (norm_add_le _ _).trans
    rw [norm_circleChar, norm_circleChar]
    linarith only [hs a ha, hs b hb]
  have hd' : |turn ψ d| ≤ 1/4 := (hs d hd).trans (by norm_num)
  refine (AddCircle.coe_eq_coe_iff_of_mem_Ico (short_pair hd' (hs d hd))
    (short_pair hx' (hs e he))).mp ?_
  rw [AddCircle.coe_add, AddCircle.coe_add]
  change circleChar ψ d + circleChar ψ d = circleChar ψ x + circleChar ψ e
  rw [← map_add, ← map_add, h]

end EntropySubgroups.Spectrum
