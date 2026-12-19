import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The elementary doubling argument for no small subgroups in a
real normed operator algebra; it does not require a Lie-group theorem. -/
noncomputable section
namespace PeakFlat.NoSmallOperatorSubgroups
open Filter

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

theorem double_step_grows (x : B) (h : ‖x-1‖≤1/2) :
    (3/2:ℝ)*‖x-1‖≤‖x^2-1‖ := by
  let y := x-1
  have e : (2:ℝ) • y=(x^2-1)-y^2 := by
    change (2:ℝ) • (x-1)=(x^2-1)-(x-1)^2
    rw [two_smul]
    noncomm_ring
  have H := norm_sub_le (x^2-1) (y^2)
  rw [←e,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
  have HY := norm_mul_le y y
  rw [←pow_two] at HY
  have h₀ : (0:ℝ)≤‖y‖ := norm_nonneg _
  have h₁ : ‖y‖≤1/2 := h
  change (3/2:ℝ)*‖y‖≤‖x^2-1‖
  nlinarith only [H,HY,mul_nonneg h₀ (sub_nonneg.mpr h₁)]

theorem eq_one_of_all_powers_small (x : B) (h : ∀ n : ℕ, ‖x^n-1‖≤1/2) :
    x=1 := by
  have H (n : ℕ) : (3/2:ℝ)^n*‖x-1‖≤‖x^(2^n)-1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have E : x^(2^(n+1))=(x^(2^n))^2 := by rw [pow_succ,pow_mul]
      rw [E,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (double_step_grows _ (h _))
  by_contra Hne
  have hD := norm_pos_iff.mpr (sub_ne_zero.mpr Hne)
  have hUnbounded := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3/2)).eventually
    (eventually_gt_atTop ((1/2)/‖x-1‖))
  obtain ⟨n,hn⟩ := hUnbounded.exists
  have hbig := (div_lt_iff₀ hD).mp hn
  exact (not_lt_of_ge ((H n).trans (h _))) hbig

#print axioms eq_one_of_all_powers_small
end PeakFlat.NoSmallOperatorSubgroups
