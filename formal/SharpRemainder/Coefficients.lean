import SharpRemainder.Data
import Mathlib.Analysis.Complex.Exponential

/-! Elementary symmetric coefficients of the other atoms and a diffuse mass.
List entries are actual masses. Zero entries are allowed. -/

noncomputable section
namespace SharpRemainder.Law

def total (ζ : ℝ) : List ℝ → ℝ
  | [] => ζ
  | x :: xs => total ζ xs + x

def pair (ζ : ℝ) : List ℝ → ℝ
  | [] => ζ^2/2
  | x :: xs => pair ζ xs + x * total ζ xs

def triple (ζ : ℝ) : List ℝ → ℝ
  | [] => ζ^3/6
  | x :: xs => triple ζ xs + x * pair ζ xs

def fourth (ζ : ℝ) : List ℝ → ℝ
  | [] => ζ^4/24
  | x :: xs => fourth ζ xs + x * triple ζ xs

def gen (u ζ : ℝ) : List ℝ → ℝ
  | [] => Real.exp (ζ*u)
  | x :: xs => (1+x*u) * gen u ζ xs

def bound (a : ℝ) (xs : List ℝ) : Prop := ∀ x ∈ xs, 0 ≤ x ∧ x ≤ a

variable {a ζ x : ℝ} {xs : List ℝ}

theorem bound.head (h : bound a (x :: xs)) : 0 ≤ x ∧ x ≤ a := h x (by simp)
theorem bound.tail (h : bound a (x :: xs)) : bound a xs :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem total_nn (hz : 0 ≤ ζ) (h : bound a xs) : 0 ≤ total ζ xs := by
  induction xs with
  | nil => exact hz
  | cons _ _ ih => exact add_nonneg (ih h.tail) h.head.1

theorem pair_nn (hz : 0 ≤ ζ) (h : bound a xs) : 0 ≤ pair ζ xs := by
  induction xs with
  | nil => rw [pair]; positivity
  | cons _ _ ih => exact add_nonneg (ih h.tail) (mul_nonneg h.head.1 (total_nn hz h.tail))

theorem triple_nn (hz : 0 ≤ ζ) (h : bound a xs) : 0 ≤ triple ζ xs := by
  induction xs with
  | nil => rw [triple]; positivity
  | cons _ _ ih => exact add_nonneg (ih h.tail) (mul_nonneg h.head.1 (pair_nn hz h.tail))

theorem fourth_nn (hz : 0 ≤ ζ) (h : bound a xs) : 0 ≤ fourth ζ xs := by
  induction xs with
  | nil => rw [fourth]; positivity
  | cons _ _ ih => exact add_nonneg (ih h.tail) (mul_nonneg h.head.1 (triple_nn hz h.tail))

theorem two_pair_le : 2*pair ζ xs ≤ total ζ xs ^ 2 := by
  induction xs with
  | nil => rw [pair, total]; linarith
  | cons x xs ih => rw [total, pair]; linarith [sq_nonneg x]

theorem le_two_pair (ha : 0 ≤ a) (hz : 0 ≤ ζ) (h : bound a xs) :
    (total ζ xs - a)*total ζ xs ≤ 2*pair ζ xs := by
  induction xs with
  | nil => rw [total, pair]; linarith [mul_nonneg ha hz]
  | cons x xs ih =>
    rw [total, pair]
    linarith [ih h.tail, mul_le_mul_of_nonneg_left h.head.2 h.head.1]

theorem le_three_triple (ha : 0 ≤ a) (hz : 0 ≤ ζ) (h : bound a xs) :
    (total ζ xs - 2*a)*pair ζ xs ≤ 3*triple ζ xs := by
  induction xs with
  | nil => rw [total, pair, triple]; linarith [mul_nonneg ha (sq_nonneg ζ)]
  | cons x xs ih =>
    rw [total, pair, triple]
    have hb := total_nn hz h.tail
    have hp := le_two_pair ha hz h.tail
    linarith [ih h.tail, mul_le_mul_of_nonneg_left hp h.head.1,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h.head.2) h.head.1) hb]

end SharpRemainder.Law
