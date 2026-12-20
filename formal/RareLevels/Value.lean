import RareLevels.Convert

/-! The conversion of the actual positive levels commutes with taking
the objective. Zero first height is handled separately. -/

noncomputable section
namespace RareLevels.Two.Rows
open Finset

variable {I : Type*} {R : Rows I} {p q α γ : ℝ}

theorem positive_identity (hpq : p.HolderConjugate q) (h : R.Valid)
    (hα : 0 < α) (hγ : 0 < γ) (i : I) :
    R.l (some i) * (R.h i ^ p + α*R.H^p)^(1/p) +
    R.r (some i) * (R.h i ^ p + γ*R.G^p)^(1/p) +
    R.m (some i) * (R.h i ^ p + (α*R.H^p + γ*R.G^p))^(1/p) =
      R.f i + R.g i + R.both i +
      levelGain p q α γ (R.s i) (R.t i) (R.f i) (R.g i) (R.both i) := by
  have hl := mul_pos hα (Real.rpow_pos_of_pos h.left p)
  have hr := mul_pos hγ (Real.rpow_pos_of_pos h.right p)
  have hh := h.height i
  rw [root_increment hpq hh hl.le,root_increment hpq hh hr.le,
    root_increment hpq hh (add_pos hl hr).le,levelGain,s,t,rate_eq p α hh h.left,
    rate_eq p γ hh h.right,← add_div]
  unfold f g both
  ring

theorem free_nonneg (h : R.Valid) (c j : Bool) : 0 ≤ R.free c j := by
  have hl := h.left
  have hr := h.right
  have h₁ := h.L none
  have h₂ := h.R' none
  have h₃ := h.M none
  cases c <;> cases j <;> simp [free,rare] <;> positivity

theorem f_nonneg (h : R.Valid) (i : I) : 0 ≤ R.f i :=
  mul_nonneg (h.height i).le (h.L _)

theorem g_nonneg (h : R.Valid) (i : I) : 0 ≤ R.g i :=
  mul_nonneg (h.height i).le (h.R' _)

theorem both_nonneg (h : R.Valid) (i : I) : 0 ≤ R.both i :=
  mul_nonneg (h.height i).le (h.M _)

variable [Fintype I]

theorem axis_nonneg (h : R.Valid) : 0 ≤ R.axis :=
  add_nonneg h.axis (sum_nonneg fun i _ => add_nonneg
    (add_nonneg (f_nonneg h i) (g_nonneg h i)) (both_nonneg h i))

theorem objective_identity (hpq : p.HolderConjugate q) (h : R.Valid)
    (hα : 0 < α) (hγ : 0 < γ) :
    R.value p α γ = total p q R.axis α γ (R.parameter p α γ)
      R.s R.t R.f R.g R.both R.free := by
  rw [value,Fintype.sum_option,total,axis,free_identity hpq h hα hγ]
  simp only [first,Real.zero_rpow hpq.pos.ne',zero_add,positive_identity hpq h hα hγ,
    sum_add_distrib]
  ring

end RareLevels.Two.Rows
