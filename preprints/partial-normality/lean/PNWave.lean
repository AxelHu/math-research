import PNQuadratic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The character and strict contraction away from the integers -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open scoped ComplexConjugate

def wave (x : ℝ) : ℂ :=
  Complex.exp ((x:ℂ) * (2 * (Real.pi:ℂ) * Complex.I))

theorem wave_cont : Continuous wave :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem wave_unit (x : ℝ) : ‖wave x‖ = 1 := by
  rw [wave,← mul_assoc]
  convert Complex.norm_exp_ofReal_mul_I (x*(2*Real.pi)) using 2
  push_cast
  rfl

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_int (n : ℤ) : wave n = 1 := by
  rw [wave,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]

theorem wave_fraction (t : ℝ) : wave (Int.fract t) = wave t := by
  have h := congrArg wave (Int.floor_add_fract t)
  rw [wave_add, wave_int,one_mul] at h
  exact h

theorem wave_nontrivial {t : ℝ} (h : 0 < t) (h' : t < 1) : wave t ≠ 1 := by
  intro same
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp same
  have hn : 2 * (Real.pi:ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have eq : t = (z:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ hn hz
  rw [eq] at h h'
  have lo : 0 < z := by exact_mod_cast h
  have hi : z < 1 := by exact_mod_cast h'
  omega

theorem wave_negative (t : ℝ) : wave (-t) = conj (wave t) := by
  have he : wave t * wave (-t) = 1 := by
    rw [← wave_add,add_neg_cancel]
    simpa using wave_int 0
  have hu : wave t * conj (wave t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_unit]
    simp
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he) (he.trans hu.symm)

theorem strict_pair {z : ℂ} (hz : ‖z‖ = 1) (ne : z ≠ 1) : ‖1+z‖ < 2 := by
  have hi := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have i := sq_pos_of_pos hi
  have zz : ‖z‖^2 = 1 := by
    rw [hz]
    norm_num
  have w : ‖1+z‖^2 + ‖z-1‖^2 = 2 * (1 + ‖z‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.add_re,Complex.one_re,Complex.add_im,Complex.sub_im,Complex.one_im]
    ring
  nlinarith

end Normality
