import CutOverlaps.GrowthSubstitute

/-! Polynomial numerator and denominator with a simultaneous
degree and relative denominator bound on a fixed compact set.
Neither the numerator nor its coefficients have to be bounded
from below. -/

noncomputable section
open Polynomial Set
namespace CutOverlaps.Growth

structure Fraction (J : Set ℂ) (f : ℂ → ℂ) (n : ℕ) where
  top : ℂ[X]
  bottom : ℂ[X]
  numerator : top.natDegree ≤ n
  denominator : bottom.natDegree ≤ n
  value : ∀ x ∈ J, top.eval x = f x * bottom.eval x
  away : ∀ x ∈ J, bottom.eval x ≠ 0
  cost : ∀ x ∈ J, ∀ y ∈ J, ‖bottom.eval x‖ ≤ (2:ℝ)^n * ‖bottom.eval y‖

namespace Fraction

variable {J : Set ℂ} {f h : ℂ → ℂ} {n m : ℕ}

def identity (J : Set ℂ) : Fraction J id 1 where
  top := X
  bottom := 1
  numerator := by simp
  denominator := by simp
  value _ _ := by simp
  away _ _ := by simp
  cost _ _ _ _ := by norm_num

def enlarge (P : Fraction J f n) (big : n ≤ m) : Fraction J f m where
  top := P.top
  bottom := P.bottom
  numerator := P.numerator.trans big
  denominator := P.denominator.trans big
  value := P.value
  away := P.away
  cost x hx y hy := (P.cost x hx y hy).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) big) (norm_nonneg _))

def compose (P : Fraction J f n) (Q : Fraction J h m) (forward : MapsTo h J J) :
    Fraction J (f ∘ h) (n*(m+1)) where
  top := substitute n P.top Q.top Q.bottom
  bottom := substitute n P.bottom Q.top Q.bottom
  numerator := (substitute_degree _ _ Q.numerator Q.denominator).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))
  denominator := (substitute_degree _ _ Q.numerator Q.denominator).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))
  value x hx := by
    rw [substitute_value P.numerator (Q.value x hx),substitute_value P.denominator
      (Q.value x hx),P.value _ (forward hx),Function.comp_apply,mul_assoc]
  away x hx := by
    rw [substitute_value P.denominator (Q.value x hx)]
    exact mul_ne_zero (P.away _ (forward hx)) (pow_ne_zero _ (Q.away x hx))
  cost x hx y hy := by
    rw [substitute_value P.denominator (Q.value x hx),substitute_value P.denominator
      (Q.value y hy),norm_mul,norm_pow,norm_mul,norm_pow]
    have first := P.cost _ (forward hx) _ (forward hy)
    have second := pow_le_pow_left₀ (norm_nonneg _) (Q.cost x hx y hy) n
    refine (mul_le_mul first second (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow,←pow_mul,mul_add,mul_one,pow_add,show n*m = m*n from Nat.mul_comm _ _]
    ring

end Fraction
end CutOverlaps.Growth
