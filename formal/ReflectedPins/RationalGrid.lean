import ReflectedPins.LevelSum

/-! A kernel-checked rational lower sum at 64 levels, with spare margin over 9/64. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Threshold

def point (i : ℕ) := (64+3*(i:ℝ))/256
def numerator (i : ℕ) := 10000*(16+3*i)/(64+3*i)
def bound (i : ℕ) := 1-(numerator i:ℝ)/10000

theorem point_min (i : ℕ) : 1/4 ≤ point i := by
  unfold point
  linarith only [Nat.cast_nonneg (α:=ℝ) i]

theorem bound_info (i : ℕ) :
    0 ≤ bound i ∧ bound i ≤ 1 ∧ 3/16 ≤ bound i*point i := by
  have hh : (numerator i:ℝ)*(64+3*(i:ℝ)) ≤ 10000*(16+3*(i:ℝ)) := by
    exact_mod_cast Nat.div_mul_le_self (10000*(16+3*i)) (64+3*i)
  have h : (numerator i:ℝ) ≤ 10000 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 64+3*(i:ℝ))
    linarith only [hh]
  unfold bound point
  exact ⟨by linarith only [h],by linarith only [Nat.cast_nonneg (α:=ℝ) (numerator i)],
    by linarith only [hh]⟩

def squares : ℕ → ℕ
| 0 => 0
| n+1 => squares n + numerator n ^ 2

theorem squares_sum (k : ℕ) :
    (squares k:ℝ) = ∑ i ∈ range k, (numerator i:ℝ)^2 := by
  induction k with
  | zero => simp [squares]
  | succ k ih => rw [squares, Nat.cast_add,Nat.cast_pow,ih,sum_range_succ]

theorem squares_value : squares 64 = 2833513244 := by decide

theorem numerical_margin :
    9/64+1/1000 ≤ 3/256*∑ i ∈ range 64, layer (bound i) := by
  have h : ∀ i : ℕ, layer (bound i) =
      (numerator i:ℝ)^2/200000000-1/32 := by
    intro i
    unfold layer bound
    ring
  simp only [h,sum_sub_distrib,div_eq_mul_inv,←sum_mul,←squares_sum,squares_value,
    sum_const,card_range,nsmul_eq_mul]
  norm_num

end Threshold

end ReflectedPins
