import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The two-unit loss in the exponent absorbs both the original e^n
diameter and all fixed constants, uniformly in the dimension index. -/
namespace MultiplicativeConvolutions.TubeExponentialScales
open Filter
open scoped Topology

theorem eventually_enlarge (M C : ℝ) (hM : 0≤M) (hC : 0≤C) :
    ∀ᶠ n : ℕ in atTop,∀ a B : ℝ,a≤B →
      Real.exp (-a*n)*(1+M*Real.exp (n:ℝ))+C*Real.exp (-B*n)≤Real.exp (-(a-2)*n) := by
  have h : Tendsto (fun n : ℕ=>Real.exp (n:ℝ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (1+M+C)] with n hn
  intro a B ha
  have hn₀ : (0:ℝ)≤n := Nat.cast_nonneg _
  have he : 1≤Real.exp (n:ℝ) := Real.one_le_exp_iff.mpr hn₀
  have hB := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) hn₀)
  have h₁ : 1+M*Real.exp (n:ℝ)+C≤(1+M+C)*Real.exp (n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left he hC]
  have h₂ : (1+M+C)*Real.exp (n:ℝ)≤Real.exp (n:ℝ)*Real.exp (n:ℝ) :=
    mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (-a*n)*(1+M*Real.exp (n:ℝ))+C*Real.exp (-a*n) := by gcongr
    _ = Real.exp (-a*n)*(1+M*Real.exp (n:ℝ)+C) := by ring
    _ ≤ Real.exp (-a*n)*(Real.exp (n:ℝ)*Real.exp (n:ℝ)) :=
      mul_le_mul_of_nonneg_left (h₁.trans h₂) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring

end MultiplicativeConvolutions.TubeExponentialScales
