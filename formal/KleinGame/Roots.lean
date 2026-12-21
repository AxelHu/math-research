import KleinGame.Game
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact eighth roots of unity
-/

noncomputable section
namespace KleinGame

open Complex

def ζ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I)

theorem fourth : ζ ^ 4 = -1 := by
  rw [ζ, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem eighth : ζ ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, fourth]
  norm_num

def phase (s : Fin 8) := ζ ^ s.val

@[simp] theorem phase_zero : phase 0 = 1 := pow_zero _

theorem phase_add (s t : Fin 8) : phase (s+t) = phase s * phase t := by
  have hp (n : ℕ) : ζ ^ (n % 8) = ζ ^ n :=
    calc
      _ = ζ ^ (n % 8 + 8 * (n/8)) := by rw [pow_add, pow_mul, eighth, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  unfold phase
  rw [Fin.val_add, hp, pow_add]

theorem phase_norm (s : Fin 8) : ‖phase s‖ = 1 := by
  rw [phase, norm_pow, ζ, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem phase_unit (s : Fin 8) : star (phase s) * phase s = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', phase_norm]
  norm_num

theorem phase_inverse {s t : Fin 8} (h : s + t = 0) : star (phase s) = phase t := by
  calc
    _ = star (phase s) * (phase s * phase t) := by rw [← phase_add, h, phase_zero, mul_one]
    _ = phase t := by rw [← mul_assoc, phase_unit, one_mul]

def signIndex (x : Row) : Fin 8 := if x = (true,0) then 4 else 0

theorem phase_sign (x : Row) : phase (signIndex x) = target x := by
  unfold signIndex target
  split
  · exact fourth
  exact phase_zero

end KleinGame
